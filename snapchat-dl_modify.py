"""The Main Snapchat Downloader Class (patched, v5).

Drop-in replacement for ``snapchat_dl/snapchat_dl.py`` of snapchat-dl 2.0.1.

v4 = v3 + fast downloads
------------------------
v3 finished every user's downloads before it looked at the next user and used
only 2 parallel download workers (plus a pause after every file), so a run took
5+ hours instead of ~1.5.  The old patch started all users' downloads in the
background at once.  Now:

* One download pool is shared by ALL users (SNAPCHAT_DL_WORKERS, default 24).
  Page fetching goes on while files download; when the run ends the process
  waits for the pool and then prints the summary.
* Time budget: when SNAPCHAT_DL_DEADLINE (unix time) is set, no new file or
  username is started after that moment, so the workflow can still zip and
  upload what it has instead of running into the job time limit.
* Download errors that cannot go away (HTTP 403/404/410 ...) are not retried,
  and a single file may take at most FILE_MAX_SECONDS.
* --dump-json works again (the folder is created before the .json is written).

v5 = v4 + one folder per day again
----------------------------------
The old pages gave every snap its own time, so a story that spans 2-3 days was
filed as <user>/<date>/ folders, one per day.  The new pages give only ONE time
for the whole story.  v5 looks for a time per snap:

  1. inside the snap id (Snapchat ids carry the creation time), else
  2. in the media file's Last-Modified header (only if it fits the story), else
  3. the story's own time (everything lands in one folder, as in v3/v4).

The log line of every user shows the days found and where the times came from.

What was wrong with the previous patched version
------------------------------------------------
Snapchat now serves profile pages in two formats:

* old: a ``<script id="__NEXT_DATA__">`` JSON block (pageProps.story.snapList)
* new: Next.js "App Router" pages.  No __NEXT_DATA__; everything sits in
  ``self.__next_f.push([1,"..."])`` chunks.  In these pages
  ``publicProfile.activeStory`` is only a SUMMARY of the current story
  (lastSnapId, snapCount, postedAtMs, thumbnailUrl).  The snaps themselves are
  in a separate ``sequence.items`` list elsewhere in the same page - the old
  patch only looked inside ``activeStory`` and so never found them.

What this version does
----------------------
* Reads both formats.  For the new one it finds the story's ``sequence.items``
  list by matching it against the summary (last snap id / number of snaps).
* If the profile page has no snaps, it also tries the page of the story's last
  snap (/@user/<lastSnapId>).
* "Profile not found" is a warning, not an error.  One bad username never
  stops the run; only MAX_CONSECUTIVE_FAILURES unreadable pages in a row do.
* Downloads are checked: failed files are logged and counted (the old code
  swallowed download errors).
* One summary line per run (also shown on the workflow run's Summary page).
* If a story still cannot be found, ONE log line says what the page contains
  and where the story's last snap id shows up, so it can be fixed quickly.
"""

import atexit
import base64
import concurrent.futures
import glob
import json
import os
import random
import re
import threading
import time
from collections import Counter
from datetime import datetime
from datetime import timezone
from email.utils import parsedate_to_datetime
from urllib.parse import quote

import requests
from loguru import logger

from snapchat_dl.utils import APIResponseError
from snapchat_dl.utils import dump_response
from snapchat_dl.utils import MEDIA_TYPE
from snapchat_dl.utils import NoStoriesFound  # noqa: F401  (kept for compatibility)
from snapchat_dl.utils import UserNotFoundError


def _env_number(name, default, cast=int):
    """A number from an environment variable (the default if unset or invalid)."""
    try:
        return cast(os.environ.get(name, "") or default)
    except ValueError:
        return default


# --------------------------------------------------------------------------- #
# Settings
# --------------------------------------------------------------------------- #
BASE_URL = os.environ.get("SNAPCHAT_BASE_URL", "https://www.snapchat.com").rstrip("/")
PAGE_PATHS = ("/@{}", "/add/{}/")  # profile page; the 2nd is an alias that redirects to the 1st
PAGE_TIMEOUT = (10, 30)  # (connect, read) seconds for page requests
MEDIA_TIMEOUT = (10, 60)  # same for media files
TRIES = 3  # requests per username when Snapchat answers 403/429/5xx or nothing
UNUSABLE_TRIES = 2  # requests per username when the page loads but has no usable data
RETRY_WAIT = (4, 12)  # seconds to wait before try 2 and try 3
MAX_CONSECUTIVE_FAILURES = 10  # usernames in a row with an unreadable page -> stop the run
MAX_UNVERIFIED_SNAPS = 300  # a story list that cannot be verified is not trusted above this size
PAGE_GAP = (1.0, 2.0)  # seconds between two profile-page requests
DOWNLOAD_WORKERS = max(1, _env_number("SNAPCHAT_DL_WORKERS", 24))  # parallel file downloads, shared by all usernames
MEDIA_RETRIES = 3  # tries per file (only for errors that can go away)
MEDIA_RETRY_WAIT = 2  # seconds x try number between two tries of a file
FILE_MAX_SECONDS = 600  # give up on a single file after this long

USER_AGENTS = (
    # try 1: the User-Agent snapchat-dl has always used
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    # try 2+: a newer browser
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/146.0.0.0 Safari/537.36",
)
MEDIA_HEADERS = {"User-Agent": USER_AGENTS[0], "Referer": "https://www.snapchat.com/"}

# --------------------------------------------------------------------------- #
# Page parsing helpers
# --------------------------------------------------------------------------- #
# Old page format:  <script id="__NEXT_DATA__" type="application/json">{...}</script>
_NEXT_DATA_RE = re.compile(
    r"""<script\b[^>]*\bid\s*=\s*["']?__NEXT_DATA__["']?[^>]*>(.*?)</script\s*>""",
    re.IGNORECASE | re.DOTALL,
)

# New page format (Next.js App Router / React Server Components "flight" data):
#   self.__next_f.push([1,"<chunk>"])  ->  the chunks joined together give rows
#   such as  1a:{...}\n  or  3:T1c,<28 bytes of text>  (length-prefixed rows
#   are not newline-terminated).
_FLIGHT_CHUNK_RE = re.compile(
    r'self\.__next_f\.push\(\[\s*1\s*,\s*"([^"\\]*(?:\\.[^"\\]*)*)"\s*\]\)',
    re.DOTALL,
)
_ROW_HEAD_RE = re.compile(rb"([0-9a-fA-F]+):")
_ROW_SIZED_RE = re.compile(rb"([ATOoUSsLlGgMmV])([0-9a-fA-F]+),")
_ROW_REF_RE = re.compile(r"^\$(?:L|@)?([0-9a-fA-F]+)$")


def _extract_next_data(html):
    """Old page format: return the ``__NEXT_DATA__`` dict, or None if absent."""
    for match in _NEXT_DATA_RE.finditer(html):
        try:
            data = json.loads(match.group(1))
        except ValueError:
            continue
        if isinstance(data, dict):
            return data
    return None


def _flight_rows(html):
    """New page format: decode the flight stream into {row_id: parsed JSON}."""
    chunks = []
    for match in _FLIGHT_CHUNK_RE.finditer(html):
        try:
            chunks.append(json.loads('"' + match.group(1) + '"'))
        except ValueError:
            continue
    if not chunks:
        return None

    # re-join surrogate pairs split across chunks; a lone surrogate becomes U+FFFD
    text = "".join(chunks).encode("utf-16", "surrogatepass").decode("utf-16", "replace")
    data = text.encode("utf-8")
    rows, pos, size = {}, 0, len(data)
    while pos < size:
        if data[pos : pos + 1] in (b"\n", b"\r"):
            pos += 1
            continue
        head = _ROW_HEAD_RE.match(data, pos)
        if not head:  # lost sync: resume at the next line
            newline = data.find(b"\n", pos)
            if newline < 0:
                break
            pos = newline + 1
            continue
        row_id, pos = head.group(1).decode("ascii").lower(), head.end()

        sized = _ROW_SIZED_RE.match(data, pos)
        if sized:  # text/binary row "<tag><hex length>,<bytes>" - not needed, skip it
            pos = sized.end() + int(sized.group(2), 16)
            continue

        newline = data.find(b"\n", pos)
        end = size if newline < 0 else newline
        payload = data[pos:end]
        pos = end + 1
        if payload[:1] in (b"[", b"{", b'"'):
            try:
                rows[row_id] = json.loads(payload.decode("utf-8"))
            except ValueError:
                pass
    return rows


def _flight_walk(node):
    """Yield every dict below ``node`` (lists and dicts, any depth)."""
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            yield cur
            stack.extend(cur.values())
        elif isinstance(cur, list):
            stack.extend(cur)


def _unwrap(value):
    """{"value": x} -> x (Snapchat wraps some scalars like that)."""
    if isinstance(value, dict) and len(value) == 1 and "value" in value:
        return value["value"]
    return value


def _deref(value, rows):
    """Follow a "$<hex>" row reference; anything else is returned unchanged."""
    if isinstance(value, str) and rows:
        ref = _ROW_REF_RE.match(value)
        if ref and ref.group(1).lower() in rows:
            return rows[ref.group(1).lower()]
    return value


def _as_int(value):
    try:
        return int(_unwrap(value))
    except (TypeError, ValueError):
        return None


def _text(value):
    """A usable string id, or "" ("$undefined" and other row markers are not ids)."""
    value = _unwrap(value)
    return value if isinstance(value, str) and not value.startswith("$") else ""


def _media_item(item):
    """{"kind","id","src",...} -> {"id","src","video"}; None if it is not a media item."""
    if not isinstance(item, dict):
        return None
    src = item.get("src")
    if isinstance(src, dict):
        src = src.get("url") or src.get("value")
    if not isinstance(src, str) or not src.startswith(("http://", "https://")):
        return None
    kind = str(item.get("kind") or "").lower()
    video = kind == "video" or (kind != "image" and ".mp4" in src.split("?")[0].lower())
    return {"id": _text(item.get("id")), "src": src, "video": video}


def _same_id(a, b):
    if not a or not b:
        return False
    return a == b or (min(len(a), len(b)) >= 12 and (a in b or b in a))


def _find_profile(rows, username):
    """The ``publicProfile`` dict of ``username`` (or the first one in the page)."""
    first = None
    for row in rows.values():
        for node in _flight_walk(row):
            profile = _deref(node.get("publicProfile"), rows)
            if not isinstance(profile, dict):
                continue
            name = _unwrap(profile.get("username"))
            if isinstance(name, str) and name.lower() == username.lower():
                return profile
            first = first or profile
    return first


def _find_sequences(rows):
    """Every ``sequence.items`` list of media in the page: [{items, parent, seq}]."""
    found, seen = [], set()
    for row in rows.values():
        for node in _flight_walk(row):
            seq = _deref(node.get("sequence"), rows)
            if not isinstance(seq, dict):
                continue
            raw = _deref(seq.get("items"), rows)
            if not isinstance(raw, list):
                continue
            items = [m for m in (_media_item(_deref(i, rows)) for i in raw) if m]
            if not items:
                continue
            key = (len(items), items[0]["src"], items[-1]["src"])
            if key in seen:  # the same list appears again in another row
                continue
            seen.add(key)
            found.append({"items": items, "parent": node, "seq": seq})
    return found


def _is_highlight(cand):
    """True if a sequence belongs to a highlight / spotlight rather than the current story."""
    for node in (cand["parent"], cand["seq"]):
        base = str(node.get("snapPathBase") or "")
        if "highlight" in base or "spotlight" in base:
            return True
    tile = cand["parent"].get("tile")
    return isinstance(tile, dict) and "/highlight/" in str(tile.get("href", ""))


def _pick_story(cands, last, count):
    """Choose the current story's snaps among the sequences of a page.

    ``last`` = id of the story's last snap, ``count`` = number of snaps (both
    from publicProfile.activeStory).  Returns (items, how) or (None, reason).
    """
    ranked = []
    for cand in cands:
        if _is_highlight(cand):
            continue
        ids = [i["id"] for i in cand["items"]]
        hit = next((n for n in range(len(ids) - 1, -1, -1) if _same_id(ids[n], last)), -1)
        ranked.append(
            {
                "items": cand["items"],
                "hit": hit,
                "count_ok": bool(count) and len(ids) == count,
                "at_end": hit == len(ids) - 1,
            }
        )
    ranked.sort(key=lambda r: (r["hit"] >= 0, r["count_ok"], r["at_end"]), reverse=True)

    if ranked and (ranked[0]["hit"] >= 0 or ranked[0]["count_ok"]):
        best = ranked[0]
        items, hit = best["items"], best["hit"]
        how = "id match" if hit >= 0 else "count match"
        if count and len(items) > count:  # the list is longer than the story: cut it down
            if hit < 0:
                return None, "sequence is longer than the story and the last snap id was not found in it"
            items = items[hit - count + 1 : hit + 1] if hit + 1 >= count else items[hit : hit + count]
            how += ", cut to {} snaps".format(count)
        return items, how
    if len(ranked) == 1 and len(ranked[0]["items"]) <= MAX_UNVERIFIED_SNAPS:
        return ranked[0]["items"], "only sequence in the page (not verified)"
    return None, "no sequence in the page matches the story summary"


def _where(rows, needle, limit=6):
    """Key paths (list indexes shown as []) where ``needle`` occurs inside a string."""
    hits = []
    if not needle:
        return hits

    def visit(node, path, depth):
        if len(hits) >= limit or depth > 40:
            return
        if isinstance(node, dict):
            for key, value in node.items():
                visit(value, path + [str(key)], depth + 1)
        elif isinstance(node, list):
            for value in node:
                visit(value, path + ["[]"], depth + 1)
        elif isinstance(node, str) and needle in node:
            where = ".".join(path)
            if where not in hits:
                hits.append(where)

    for row in rows.values():
        visit(row, [], 0)
    return hits


def _story_diag(rows, meta, cands):
    """One line that shows what a page with an unfound story contains."""
    parts = [
        "rows={}".format(len(rows)),
        "summary: snapCount={} last_id_length={}".format(meta["count"], len(meta["last"])),
    ]
    for cand in cands[:6]:
        ids = [i["id"] for i in cand["items"]]
        hit = any(_same_id(i, meta["last"]) for i in ids)
        parts.append(
            "sequence(len={} has_last_id={} highlight={} parent_keys={})".format(
                len(ids), hit, _is_highlight(cand), sorted(cand["parent"])[:8]
            )
        )
    if not cands:
        parts.append("no sequence.items lists in the page")
    parts.append("last id occurs at: {}".format(_where(rows, meta["last"]) or "nowhere"))
    return " | ".join(parts)


def _flight_story(rows, username, meta=None):
    """Current story of a new-format page.

    Returns (state, items, posted_at, meta, note); state is
      "items"   - snaps found (``items``)
      "none"    - the profile has no active story
      "unknown" - profile / story not recognised (``note`` says why)
    ``meta`` (from an earlier page of the same user) skips the profile lookup.
    """
    if meta is None:
        profile = _find_profile(rows, username)
        if profile is None:
            return "unknown", [], None, None, "no publicProfile in the page"
        story = _deref(profile.get("activeStory"), rows)
        if not isinstance(story, dict) or _unwrap(story.get("snapCount")) in (0, "0"):
            return "none", [], None, None, ""
        posted = _as_int(story.get("postedAtMs"))
        posted = posted // 1000 if posted else None
        if posted and abs(time.time() - posted) > 60 * 86400:  # not a plausible time
            posted = None
        meta = {
            "last": _text(story.get("lastSnapId")),
            "count": _as_int(story.get("snapCount")) or 0,
            "posted": posted,
        }

    cands = _find_sequences(rows)
    items, how = _pick_story(cands, meta["last"], meta["count"])
    if items:
        return "items", items, meta["posted"], meta, how
    return "unknown", [], meta["posted"], meta, "{} | {}".format(how, _story_diag(rows, meta, cands))


def _id_time(snap_id, ref=None):
    """Unix seconds hidden in a Snapchat snap id, or None.

    Snapchat ids are URL-safe base64 and (normally) carry two 6-byte big-endian
    millisecond timestamps.  Instead of relying on exact offsets every 6-byte window
    of the decoded id is tried; only a value in the plausible range counts (around
    ``ref``, the story's own time, when known - otherwise the last 60 days).  Random
    bytes land in such a range very rarely (about 1 in 50,000 windows at worst).
    """
    if not isinstance(snap_id, str) or len(snap_id) < 12:
        return None
    try:
        raw = base64.urlsafe_b64decode(snap_id + "=" * (-len(snap_id) % 4))
    except ValueError:
        return None
    now = time.time()
    if ref:
        low, high = ref - 10 * 86400, min(ref + 4 * 86400, now + 86400)
    else:
        low, high = now - 60 * 86400, now + 86400
    hits = [
        value
        for value in (int.from_bytes(raw[i : i + 6], "big") for i in range(len(raw) - 5))
        if low * 1000 <= value <= high * 1000
    ]
    return int(min(hits) / 1000) if hits else None


def _snaps_from_items(items, posted_at):
    """Convert story items to the dict layout of the old ``snapList``.

    The new format has no per-snap times.  A snap gets the time hidden in its id
    when there is one; otherwise the story's time (``_tsrc`` = "story"), which the
    downloader may still refine from the file's Last-Modified header.
    """
    story_time = posted_at or int(time.time())
    snaps = []
    for number, item in enumerate(items, start=1):
        stamp = _id_time(item["id"], posted_at)
        snaps.append(
            {
                "snapId": {"value": item["id"] or "snap{}".format(number)},
                "snapUrls": {"mediaUrl": item["src"]},
                "snapMediaType": 1 if item["video"] else 0,
                "timestampInSec": {"value": str(stamp or story_time)},
                "_tsrc": "id" if stamp else "story",
                "_posted": posted_at,
            }
        )
    return snaps


def _headers(attempt):
    """Request headers; retries look like a normal browser navigation."""
    headers = {"User-Agent": USER_AGENTS[(attempt - 1) % len(USER_AGENTS)]}
    if attempt > 1:
        headers.update(
            {
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
                "Accept-Language": "en-US,en;q=0.9",
                "Upgrade-Insecure-Requests": "1",
            }
        )
    return headers


def _wait(attempt, response=None):
    """Seconds to wait before the next try (honours Retry-After, capped at 60)."""
    delay = RETRY_WAIT[min(attempt, len(RETRY_WAIT)) - 1]
    retry_after = response.headers.get("Retry-After", "") if response is not None else ""
    if retry_after.isdigit():
        delay = max(delay, min(int(retry_after), 60))
    return delay + random.uniform(0, 2)


def _fmt(timestamp, format_str):
    return datetime.fromtimestamp(timestamp, timezone.utc).strftime(format_str)


class _Batch:
    """Progress of one username's downloads (updated by the worker threads)."""

    def __init__(self, username, total):
        self.username = username
        self.total = total
        self.done = self.saved = self.failed = self.skipped = 0
        self.days = Counter()  # folder date -> files
        self.sources = Counter()  # where the dates came from -> files


class SnapchatDL:
    """Interact with Snapchat API to download story."""

    def __init__(
        self,
        directory_prefix=".",
        max_workers=2,
        limit_story=-1,
        sleep_interval=1,
        quiet=False,
        dump_json=False,
    ):
        self.directory_prefix = os.path.abspath(os.path.normpath(directory_prefix))
        self.max_workers = max_workers
        self.limit_story = limit_story
        self.sleep_interval = sleep_interval
        self.quiet = quiet
        self.dump_json = dump_json
        self.response_ok = requests.codes.get("ok")
        self._note = ""  # what the last page looked like (for the log)
        self._consecutive_failures = 0  # usernames in a row without a readable page
        self._last_page = None  # monotonic time of the last page request
        self._deadline = _env_number("SNAPCHAT_DL_DEADLINE", 0.0, float)  # unix time, 0 = no time budget
        self._budget_logged = False
        self._lock = threading.Lock()  # guards the statistics the download threads update
        self.sources = Counter()  # where the snap dates came from (all usernames)
        self._probe_logged = False  # already logged an example of a snap whose time could not be found?
        self.stats = {
            "stories": 0,
            "snaps": 0,
            "no_story": 0,
            "missing": 0,
            "unreadable": 0,
            "failed_files": 0,
            "skipped_files": 0,
            "skipped_users": 0,
        }
        # ONE pool for all usernames: downloads overlap with fetching the next profile pages
        self._pool = concurrent.futures.ThreadPoolExecutor(
            max_workers=max(int(max_workers or 1), DOWNLOAD_WORKERS), thread_name_prefix="snap-dl"
        )
        atexit.register(self._summary)  # runs after the pool has finished (the interpreter joins its threads first)

    # ------------------------------------------------------------------ #
    # Page handling
    # ------------------------------------------------------------------ #
    @staticmethod
    def _parse_next_data(content):
        """Old page format: parse the __NEXT_DATA__ JSON."""
        try:
            page_props = content["props"]["pageProps"]
            if "userProfile" not in page_props:
                raise UserNotFoundError
            user_profile = page_props["userProfile"]
            user_info = user_profile[user_profile["$case"]]
            story_data = page_props.get("story")
            if isinstance(story_data, dict) and "snapList" in story_data:
                stories = story_data["snapList"]
            else:
                stories = []
            curated = page_props.get("curatedHighlights", [])
            return stories, user_info, curated, curated
        except (IndexError, KeyError, ValueError, TypeError) as exc:
            logger.error(
                "[snapchat-dl] __NEXT_DATA__ found but its layout changed ({}: {})".format(exc.__class__.__name__, exc)
            )
            raise APIResponseError

    def _read_page(self, username, html, meta=None):
        """Decode one page -> (kind, result, note, meta).

        kind: "ok" (result = the 4-tuple of _web_fetch_story), "missing" (no profile
        in the page) or "unusable" (profile found but its story was not).
        """
        data = _extract_next_data(html)
        if data is not None:  # old page format
            try:
                return "ok", self._parse_next_data(data), "old page format", None
            except UserNotFoundError:
                return "missing", None, "old page format without userProfile", None

        try:
            rows = _flight_rows(html)
            if not rows:
                return "unusable", None, "no page data (neither __NEXT_DATA__ nor __next_f)", None
            state, items, posted_at, meta, note = _flight_story(rows, username, meta)
        except Exception as exc:  # best-effort parser: never let it crash the run
            return "unusable", None, "could not decode the page: {}: {}".format(exc.__class__.__name__, exc), meta

        if state == "none":
            return "ok", ([], {"username": username}, [], []), "new page format, no active story", None
        if state == "items":
            snaps = _snaps_from_items(items, posted_at)
            return "ok", (snaps, {"username": username}, [], []), "new page format ({})".format(note), meta
        if meta is None:
            return "missing", None, note, None
        return "unusable", None, note, meta

    def _get_page(self, url, attempt):
        """GET one profile page, PAGE_GAP seconds after the previous page request."""
        if self._last_page is not None:
            wait = self._last_page + random.uniform(*PAGE_GAP) - time.monotonic()
            if wait > 0:
                time.sleep(wait)
        try:
            return requests.get(url, headers=_headers(attempt), timeout=PAGE_TIMEOUT)
        finally:
            self._last_page = time.monotonic()

    def _story_page(self, username, meta):
        """Second chance: the page of the story's last snap (/@user/<lastSnapId>)."""
        if not meta or not meta.get("last"):
            return None
        url = "{}/@{}/{}".format(BASE_URL, username, quote(meta["last"], safe=""))
        try:
            response = self._get_page(url, 2)
        except requests.RequestException:
            return None
        if response.status_code != 200:
            return None
        kind, result, note, _ = self._read_page(username, response.text or "", meta)
        if kind == "ok":
            self._note = note + " via story page"
            return result
        return None

    def _web_fetch_story(self, username):
        """Download user stories from Web.

        Args:
            username (str): Snapchat `username`

        Raises:
            UserNotFoundError: no such profile / profile is not public
            APIResponseError: Snapchat returned nothing usable

        Returns:
            (list, dict, list, list): stories, user_info, curated, spot highlights
        """
        meta, kind = None, "retry"
        self._note = "no response"
        for attempt in range(1, TRIES + 1):
            url = BASE_URL + PAGE_PATHS[(attempt - 1) % len(PAGE_PATHS)].format(username)
            response = None
            try:
                response = self._get_page(url, attempt)
            except requests.RequestException as exc:
                kind, self._note = "retry", "request failed: {}".format(exc.__class__.__name__)
            else:
                code = response.status_code
                if code == 404:
                    self._note = "HTTP 404"
                    raise UserNotFoundError
                if code in (403, 429) or code >= 500:
                    kind, self._note = "retry", "HTTP {}".format(code)
                else:
                    kind, result, self._note, found = self._read_page(username, response.text or "")
                    meta = found or meta
                    if kind == "ok":
                        return result
                    if kind == "unusable":  # profile found, story not: try the story's own page
                        result = self._story_page(username, meta)
                        if result is not None:
                            return result

            if attempt >= (TRIES if kind == "retry" else UNUSABLE_TRIES):
                break
            time.sleep(_wait(attempt, response))

        if kind == "missing":
            raise UserNotFoundError
        raise APIResponseError

    # ------------------------------------------------------------------ #
    # Media download (runs in the shared pool)
    # ------------------------------------------------------------------ #
    def _out_of_time(self):
        """True once the time budget (SNAPCHAT_DL_DEADLINE) is used up."""
        return bool(self._deadline) and time.time() > self._deadline

    @staticmethod
    def _dest(job, stamp):
        """<user>/<YYYY-MM-DD>/<NNN>_<YYYY-MM-DD_HH-MM-SS>_<id>_<user>.<ext> for a snap taken at ``stamp``."""
        return os.path.join(
            job["base"],
            _fmt(stamp, "%Y-%m-%d"),
            "{:03d}_{}_{}_{}.{}".format(
                job["index"], _fmt(stamp, "%Y-%m-%d_%H-%M-%S"), job["tag"], job["username"], job["ext"]
            ),
        )

    @staticmethod
    def _existing(job):
        """A non-empty copy of this snap in any day folder (from an earlier run), or None."""
        name = glob.escape("{:03d}_".format(job["index"])) + "*" + glob.escape(
            "_{}_{}.{}".format(job["tag"], job["username"], job["ext"])
        )
        for path in glob.glob(os.path.join(glob.escape(job["base"]), "*", name)):
            if os.path.isfile(path) and os.path.getsize(path) > 0:
                return path
        return None

    @staticmethod
    def _header_time(response, job):
        """Upload time from the file's Last-Modified header, if it is plausible for this story."""
        try:
            stamp = parsedate_to_datetime(response.headers.get("Last-Modified", "")).timestamp()
        except (TypeError, ValueError, IndexError):
            return None
        ref = job["posted"] or time.time()
        return int(stamp) if ref - 14 * 86400 <= stamp <= ref + 3600 else None

    def _log_missing_time(self, response, job):
        """Once per run: show a snap whose time could not be found, so the cause is visible in the log."""
        with self._lock:
            if self._probe_logged:
                return
            self._probe_logged = True
        logger.info(
            "[snapchat-dl] no per-snap time found - sample snap id: {!r} | Last-Modified header: {!r} | story time: {}".format(
                job["id"], response.headers.get("Last-Modified"), job["posted"]
            )
        )

    def _download_media(self, job):
        """Download one snap into its day folder -> ("ok" / "exists", path, where its date came from)."""
        found = self._existing(job)
        if found:
            return "exists", found, job["tsrc"]
        part = None
        error = None
        for attempt in range(1, MEDIA_RETRIES + 1):
            wait = MEDIA_RETRY_WAIT * attempt
            try:
                started = time.monotonic()
                with requests.get(job["url"], headers=MEDIA_HEADERS, stream=True, timeout=MEDIA_TIMEOUT) as response:
                    code = response.status_code
                    if code != 200:
                        error = requests.HTTPError("HTTP {}".format(code))
                        if 400 <= code < 500 and code not in (408, 429):
                            break  # expired / forbidden / gone: trying again cannot help
                        retry_after = response.headers.get("Retry-After", "")
                        if retry_after.isdigit():
                            wait = max(wait, min(int(retry_after), 60))
                        raise error
                    final, source = self._dest(job, job["ts"]), job["tsrc"]
                    if source == "story":  # no time of its own: try the file's upload time
                        stamp = self._header_time(response, job)
                        if stamp:
                            final, source = self._dest(job, stamp), "header"
                        else:
                            self._log_missing_time(response, job)
                    os.makedirs(os.path.dirname(final), exist_ok=True)
                    part = final + ".part"
                    with open(part, "wb") as handle:
                        for chunk in response.iter_content(chunk_size=1 << 20):
                            handle.write(chunk)
                            if time.monotonic() - started > FILE_MAX_SECONDS:
                                raise requests.Timeout("file took longer than {} s".format(FILE_MAX_SECONDS))
                if os.path.getsize(part) == 0:
                    raise OSError("empty file")
                os.replace(part, final)
                time.sleep(self.sleep_interval)  # rate limiting
                return "ok", final, source
            except (requests.RequestException, OSError) as exc:
                error = exc
                if attempt >= MEDIA_RETRIES or self._out_of_time():
                    break
                time.sleep(wait)
        if part and os.path.exists(part):
            os.remove(part)
        raise error

    def _download_safe(self, job):
        """-> (status, path, date source); status is "ok" / "exists" / "skipped" (no time left) / "failed (...)"."""
        if self._out_of_time():
            return "skipped", self._dest(job, job["ts"]), job["tsrc"]
        try:
            return self._download_media(job)
        except Exception as exc:  # report it, keep going
            return "failed ({}: {})".format(exc.__class__.__name__, exc), self._dest(job, job["ts"]), job["tsrc"]

    def _run_job(self, batch, job):
        """Worker-thread entry point: download one file, then do the book-keeping."""
        status, path, source = self._download_safe(job)
        with self._lock:
            batch.done += 1
            if status in ("ok", "exists"):
                batch.saved += 1
                batch.days[os.path.basename(os.path.dirname(path))] += 1
                batch.sources[source] += 1
            elif status == "skipped":
                batch.skipped += 1
            else:
                batch.failed += 1
                logger.error("[snapchat-dl] {} {}".format(os.path.basename(path), status))
            if batch.done < batch.total:
                return
            self.stats["snaps"] += batch.saved  # last file of this username
            self.stats["failed_files"] += batch.failed
            self.stats["skipped_files"] += batch.skipped
            self.sources.update(batch.sources)
        late = ", {} skipped (time budget)".format(batch.skipped) if batch.skipped else ""
        days = ", ".join("{}x{}".format(day, count) for day, count in sorted(batch.days.items())) or "-"
        origin = ", ".join("{} {}".format(name, count) for name, count in sorted(batch.sources.items())) or "-"
        logger.info(
            "[✔] {} stories downloaded ({} saved, {} failed{}) | days: {} | times from: {}".format(
                batch.username, batch.saved, batch.failed, late, days, origin
            )
        )

    # ------------------------------------------------------------------ #
    # Public API
    # ------------------------------------------------------------------ #
    def download(self, username):
        """Download Snapchat Story for `username`.

        The files are downloaded by the shared pool, so this returns as soon as
        they are queued; the process waits for the pool when it exits.

        Args:
            username (str): Snapchat `username`

        Returns:
            [bool]: True if a story was found and queued
        """
        if self._out_of_time():
            self.stats["skipped_users"] += 1
            if not self._budget_logged:
                self._budget_logged = True
                logger.warning("[snapchat-dl] time budget used up - skipping the remaining usernames of this run")
            return False

        try:
            stories, snap_user, *_ = self._web_fetch_story(username)
        except UserNotFoundError:
            self._consecutive_failures = 0  # Snapchat answered normally
            self.stats["missing"] += 1
            logger.warning("[snapchat-dl] {}: profile not found or not public ({})".format(username, self._note))
            return False
        except APIResponseError:
            self._consecutive_failures += 1
            self.stats["unreadable"] += 1
            logger.error(
                "[snapchat-dl] {} skipped: no usable data from Snapchat ({} in a row) - {}".format(
                    username, self._consecutive_failures, self._note
                )
            )
            if self._consecutive_failures >= MAX_CONSECUTIVE_FAILURES:
                raise RuntimeError(
                    "Snapchat returned no usable page for {} usernames in a row - stopping this run "
                    "(see the [snapchat-dl] lines above for what the pages looked like).".format(
                        MAX_CONSECUTIVE_FAILURES
                    )
                )
            return False
        self._consecutive_failures = 0

        if len(stories) == 0:
            self.stats["no_story"] += 1
            if self.quiet is False:
                logger.info("\033[91m{}\033[0m has no stories".format(username))
            return False

        if self.limit_story > -1:
            stories = stories[0 : self.limit_story]

        logger.info("[+] {} has {} stories".format(username, len(stories)))

        # chronological order (stable: snaps without a time of their own keep the page order)
        stories.sort(key=lambda x: int(x["timestampInSec"]["value"]))

        jobs = []
        for index, media in enumerate(stories, start=1):
            snap_id = str(media["snapId"]["value"])
            job = {
                "id": snap_id,
                "url": media["snapUrls"]["mediaUrl"],
                "base": os.path.join(self.directory_prefix, username),
                "index": index,
                "tag": re.sub(r"[^A-Za-z0-9_-]", "_", snap_id[-8:]) or "snap",  # last 8 chars: keeps names short
                "username": username,
                "ext": MEDIA_TYPE[media["snapMediaType"]],
                "ts": int(media["timestampInSec"]["value"]),
                "tsrc": media.get("_tsrc", "page"),  # where the time came from: page / id / story
                "posted": media.get("_posted"),  # the story's own time, if the page gave one
            }

            if self.dump_json:
                filename_json = self._dest(job, job["ts"]) + ".json"
                os.makedirs(os.path.dirname(filename_json), exist_ok=True)
                media_json = dict(media)
                media_json["snapUser"] = snap_user
                dump_response(media_json, filename_json)

            jobs.append(job)

        batch = _Batch(username, len(jobs))
        with self._lock:
            self.stats["stories"] += 1
        for job in jobs:
            self._pool.submit(self._run_job, batch, job)
        return True

    def _summary(self):
        """One line per run, also on the workflow run's Summary page."""
        stats = self.stats
        if sum(stats.values()) == 0:
            return
        line = (
            "{} stories with {} snaps saved, {} without a story, {} profiles not found/not public, "
            "{} unreadable pages, {} failed files".format(
                stats["stories"],
                stats["snaps"],
                stats["no_story"],
                stats["missing"],
                stats["unreadable"],
                stats["failed_files"],
            )
        )
        if stats["skipped_files"] or stats["skipped_users"]:
            line += ", {} files and {} usernames skipped (time budget)".format(
                stats["skipped_files"], stats["skipped_users"]
            )
        if self.sources:
            line += ", snap dates from: {}".format(
                ", ".join("{} {}".format(name, count) for name, count in sorted(self.sources.items()))
            )
        group = os.path.basename(self.directory_prefix)
        logger.info("[snapchat-dl] summary ({}): {}".format(group, line))
        path = os.environ.get("GITHUB_STEP_SUMMARY")
        if path:
            try:
                with open(path, "a", encoding="utf-8") as handle:
                    handle.write("- **{}**: {}\n".format(group, line))
            except OSError:
                pass
