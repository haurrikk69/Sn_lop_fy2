"""The Main Snapchat Downloader Class (patched).

Changes compared with the previous patched version
--------------------------------------------------
* Snapchat is moving its website to the Next.js "App Router".  Pages served
  that way have no <script id="__NEXT_DATA__"> block (the only thing the old
  code looked for); the data sits in self.__next_f.push([1,"..."]) chunks.
  Both page formats are handled now (the new one on a best-effort basis).
* Page fetches have a timeout and are retried (alternating the /add/ and /@
  profile URLs and the User-Agent), because Snapchat currently serves both
  page formats.
* When a page still cannot be used, one diagnostic line is logged (HTTP
  status, title, size, page format ...) so the cause shows up in the log.
* A failing username no longer kills the rest of the run.  After
  MAX_CONSECUTIVE_FAILURES in a row the run stops with a clear error instead
  of burning runner minutes.
"""

import concurrent.futures
import json
import os
import random
import re
import time
from urllib.parse import urlparse

import requests
from loguru import logger

from snapchat_dl.downloader import download_url
from snapchat_dl.utils import APIResponseError
from snapchat_dl.utils import dump_response
from snapchat_dl.utils import MEDIA_TYPE
from snapchat_dl.utils import NoStoriesFound  # noqa: F401  (kept for compatibility)
from snapchat_dl.utils import strf_time
from snapchat_dl.utils import UserNotFoundError

# --------------------------------------------------------------------------- #
# Settings
# --------------------------------------------------------------------------- #
PAGE_URLS = (
    "https://www.snapchat.com/add/{}/",  # what this script has always used
    "https://www.snapchat.com/@{}",  # canonical profile URL
)
FETCH_ATTEMPTS = 3  # page fetches per username before giving up
FETCH_BACKOFF = (4, 12)  # seconds to wait before try 2 and try 3
FETCH_TIMEOUT = (10, 30)  # (connect, read) timeout in seconds
MAX_CONSECUTIVE_FAILURES = 5  # usernames in a row without a usable page -> stop

USER_AGENTS = (
    # try 1: the User-Agent that worked until now
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    # tries 2 and 3: newer browsers (bump the version now and then)
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/146.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/146.0.0.0 Safari/537.36",
)

# --------------------------------------------------------------------------- #
# Page parsing helpers
# --------------------------------------------------------------------------- #
# Old page format:  <script id="__NEXT_DATA__" type="application/json">{...}</script>
# (any attribute order, extra attributes such as nonce/crossorigin, line breaks)
_NEXT_DATA_RE = re.compile(
    r"""<script\b[^>]*\bid\s*=\s*["']?__NEXT_DATA__["']?[^>]*>(.*?)</script\s*>""",
    re.IGNORECASE | re.DOTALL,
)

# New page format (Next.js App Router / React Server Components "flight" data):
#   self.__next_f.push([1,"<chunk>"])  ->  chunks joined together give rows
#   such as  1a:{...}\n  or  3:T1c,<28 bytes of text>  (length-prefixed rows
#   are not newline-terminated).
_FLIGHT_CHUNK_RE = re.compile(
    r'self\.__next_f\.push\(\[\s*1\s*,\s*"([^"\\]*(?:\\.[^"\\]*)*)"\s*\]\)',
    re.DOTALL,
)
_ROW_HEAD_RE = re.compile(rb"([0-9a-fA-F]+):")
_ROW_SIZED_RE = re.compile(rb"([ATOoUSsLlGgMmV])([0-9a-fA-F]+),")
_ROW_REF_RE = re.compile(r"^\$(?:L|@)?([0-9a-fA-F]+)$")
_STORY_TIME_KEYS = ("postedAtMs", "timestampMs", "uploadTimestampMs", "lastUpdateTimestampMs")
_PROBE_KEY_RE = re.compile(r"story|snap|playback|sequence|highlight|item|profile", re.IGNORECASE)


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


def _flight_walk(node, rows=None):
    """Yield every dict below ``node``; with ``rows`` also follow "$<hex>" row references."""
    seen, stack = set(), [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            yield cur
            stack.extend(cur.values())
        elif isinstance(cur, list):
            stack.extend(cur)
        elif rows and isinstance(cur, str) and cur.startswith("$"):
            ref = _ROW_REF_RE.match(cur)
            if ref:
                row_id = ref.group(1).lower()
                if row_id in rows and row_id not in seen:
                    seen.add(row_id)
                    stack.append(rows[row_id])


def _flight_story_time(story, rows):
    """Best guess (unix seconds) for when the story was posted, or None."""
    now = time.time()
    for key in _STORY_TIME_KEYS:
        for node in _flight_walk(story, rows):
            try:
                seconds = int(node.get(key)) / 1000.0
            except (TypeError, ValueError):
                continue
            if now - 7 * 86400 <= seconds <= now + 86400:
                return int(seconds)
    return None


def _flight_active_story(rows):
    """Find the current public story in decoded App Router rows.

    Returns (state, items, posted_at):
      "items"   - media found; ``items`` is a list of {kind, id, src}
      "none"    - a public profile was found and it has no active story
      "unknown" - page not recognised (no public profile / story without media)
    """
    profile_seen = unreadable = False
    for row in rows.values():
        for node in _flight_walk(row):
            if "publicProfile" in node:
                profile_seen = True
            if "activeStory" not in node:
                continue
            story = node["activeStory"]
            if isinstance(story, str):
                ref = _ROW_REF_RE.match(story)
                if ref:
                    story = rows.get(ref.group(1).lower())
            if not story or story == "$undefined":
                continue
            for sub in _flight_walk(story, rows):
                items = sub.get("items")
                if isinstance(items, list) and any(isinstance(i, dict) and "src" in i for i in items):
                    return "items", items, _flight_story_time(story, rows)
            unreadable = True
    if profile_seen and not unreadable:
        return "none", [], None
    return "unknown", [], None


def _snaps_from_items(items, posted_at):
    """Convert App Router story items to the dict layout of the old ``snapList``."""
    posted_at = posted_at or int(time.time())  # no per-snap times in the new format
    snaps = []
    for item in items:
        if not isinstance(item, dict):
            continue
        src = item.get("src")
        if isinstance(src, dict):
            src = src.get("url") or src.get("value")
        if not isinstance(src, str) or not src.startswith("http"):
            continue
        snap_id = item.get("id")
        if not isinstance(snap_id, str) or snap_id.startswith("$"):
            snap_id = "snap{}".format(len(snaps) + 1)
        kind = str(item.get("kind") or "").lower()
        is_video = kind == "video" or (not kind and ".mp4" in src)
        snaps.append(
            {
                "snapId": {"value": snap_id},
                "snapUrls": {"mediaUrl": src},
                "snapMediaType": 1 if is_video else 0,
                "timestampInSec": {"value": str(posted_at)},
                "_ext": "mp4" if is_video else "jpg",
            }
        )
    return snaps


def _flight_probe(rows):
    """Short description of what a new-format page contains (for the log)."""
    keys, profile_keys, story, first_items = set(), None, "absent", None
    for row in rows.values():
        for node in _flight_walk(row):
            keys.update(k for k in node if isinstance(k, str) and _PROBE_KEY_RE.search(k))
            if profile_keys is None and isinstance(node.get("publicProfile"), dict):
                profile_keys = sorted(node["publicProfile"])[:20]
            if story == "absent" and "activeStory" in node:
                value = node["activeStory"]
                story = "dict keys={}".format(sorted(value)[:15]) if isinstance(value, dict) else repr(value)[:40]
            items = node.get("items")
            if first_items is None and isinstance(items, list) and items and isinstance(items[0], dict):
                first_items = "{} items, keys={}".format(len(items), sorted(items[0])[:12])
    return "rows={} | publicProfile keys={} | activeStory={} | first items list={} | related keys={}".format(
        len(rows), profile_keys, story, first_items, sorted(keys)[:40]
    )


def _describe_response(response):
    """One line describing a page we could not use (never includes the username)."""
    html = response.text or ""
    title = re.search(r"<title[^>]*>(.*?)</title>", html, re.IGNORECASE | re.DOTALL)
    title = " ".join(title.group(1).split())[:80] if title else "-"
    text = re.sub(r"(?is)<(script|style)\b.*?</\1\s*>", " ", html)
    text = " ".join(re.sub(r"(?s)<[^>]+>", " ", text).split())[:150]
    final = urlparse(response.url)
    segment = final.path.strip("/").split("/")[0]
    segment = "@..." if segment.startswith("@") else segment
    return (
        "HTTP {} | {:,} bytes | {} | redirects={} | final={}/{} | title={!r} | "
        "__NEXT_DATA__ in page={} | __next_f in page={} | text={!r}"
    ).format(
        response.status_code,
        len(html),
        response.headers.get("content-type", "-").split(";")[0],
        len(response.history),
        final.netloc,
        segment,
        title,
        "__NEXT_DATA__" in html,
        "__next_f" in html,
        text,
    )


def _retry_delay(attempt, response=None):
    """Seconds to wait before the next try (honours Retry-After, capped at 60)."""
    delay = FETCH_BACKOFF[min(attempt, len(FETCH_BACKOFF)) - 1]
    retry_after = response.headers.get("Retry-After", "") if response is not None else ""
    if retry_after.isdigit():
        delay = max(delay, min(int(retry_after), 60))
    return delay + random.uniform(0, 2)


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
        self._last_fetch = None  # monotonic time of the last page request
        self._consecutive_failures = 0  # usernames in a row without a usable page
        self._probed = False  # new-format structure already logged?

    def _get_page(self, username, attempt):
        """GET one profile page (try 1 = exactly what the script always sent)."""
        if self._last_fetch is not None:  # space requests out by --sleep-interval
            wait = self._last_fetch + self.sleep_interval - time.monotonic()
            if wait > 0:
                time.sleep(wait + random.uniform(0, 1))

        url = PAGE_URLS[(attempt - 1) % len(PAGE_URLS)].format(username)
        headers = {"User-Agent": USER_AGENTS[(attempt - 1) % len(USER_AGENTS)]}
        if attempt > 1:  # retries look like a normal browser navigation
            headers.update(
                {
                    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Upgrade-Insecure-Requests": "1",
                }
            )
        try:
            return requests.get(url, headers=headers, timeout=FETCH_TIMEOUT)
        finally:
            self._last_fetch = time.monotonic()

    @staticmethod
    def _parse_next_data(content):
        """Old page format: parse the __NEXT_DATA__ JSON."""
        try:
            page_props = content["props"]["pageProps"]
            if "userProfile" not in page_props:
                logger.warning(
                    "[snapchat-dl] page data has no userProfile (pageProps keys: {})".format(sorted(page_props))
                )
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

    def _parse_flight(self, html, username):
        """New page format: same 4-tuple as _web_fetch_story, or None if unusable."""
        try:
            rows = _flight_rows(html)
            if not rows:
                return None
            state, items, posted_at = _flight_active_story(rows)
            snaps = _snaps_from_items(items, posted_at) if state == "items" else []
            if not self._probed:  # log the page structure once per run
                self._probed = True
                logger.info(
                    "[snapchat-dl] page served in the NEW App Router format | result={} ({} snaps) | {}".format(
                        state, len(snaps), _flight_probe(rows)
                    )
                )
        except Exception as exc:  # best-effort parser: never let it crash the run
            logger.warning("[snapchat-dl] could not decode the new page format: {}: {}".format(exc.__class__.__name__, exc))
            return None
        if state == "unknown" or (state == "items" and not snaps):
            return None
        return snaps, {"username": username}, [], []

    def _web_fetch_story(self, username):
        """Download user stories from Web.

        Args:
            username (str): Snapchat `username`

        Raises:
            APIResponseError: Snapchat returned nothing usable
            UserNotFoundError: no such / no public profile

        Returns:
            (list, dict, list, list): stories, user_info, curated, spot highlights
        """
        problem = "no response"
        for attempt in range(1, FETCH_ATTEMPTS + 1):
            response = None
            try:
                response = self._get_page(username, attempt)
            except requests.RequestException as exc:
                problem = "request failed: {}".format(exc.__class__.__name__)
            else:
                html = response.text or ""
                page_data = _extract_next_data(html)
                if page_data is not None:  # old page format
                    try:
                        return self._parse_next_data(page_data)
                    except UserNotFoundError:
                        if response.status_code not in (403, 429) and response.status_code < 500:
                            raise
                        # a block / rate-limit / server error page, not a missing user: retry
                        problem = _describe_response(response)
                else:
                    if response.status_code == 404:
                        raise UserNotFoundError
                    result = self._parse_flight(html, username)  # new page format
                    if result is not None:
                        return result
                    problem = _describe_response(response)

            logger.warning(
                "[snapchat-dl] try {}/{}: no usable page data - {}".format(attempt, FETCH_ATTEMPTS, problem)
            )
            if attempt < FETCH_ATTEMPTS:
                time.sleep(_retry_delay(attempt, response))
        raise APIResponseError

    def download(self, username):
        """Download Snapchat Story for `username`.

        Args:
            username (str): Snapchat `username`

        Returns:
            [bool]: True if stories were found and queued for download
        """
        try:
            stories, snap_user, *_ = self._web_fetch_story(username)
        except UserNotFoundError:
            self._consecutive_failures = 0  # Snapchat answered normally
            logger.error("[snapchat-dl] {}: profile not found or not public".format(username))
            return False
        except APIResponseError:
            self._consecutive_failures += 1
            logger.error(
                "[snapchat-dl] {} skipped: no usable data from Snapchat ({} in a row)".format(
                    username, self._consecutive_failures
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
            if self.quiet is False:
                logger.info("\033[91m{}\033[0m has no stories".format(username))
            return False

        if self.limit_story > -1:
            stories = stories[0 : self.limit_story]

        logger.info("[+] {} has {} stories".format(username, len(stories)))

        # Sort stories by timestamp to ensure chronological order
        stories.sort(key=lambda x: int(x["timestampInSec"]["value"]))

        executor = concurrent.futures.ThreadPoolExecutor(max_workers=self.max_workers)
        try:
            for index, media in enumerate(stories, start=1):
                snap_id = media["snapId"]["value"]
                media_url = media["snapUrls"]["mediaUrl"]
                media_type = media["snapMediaType"]
                timestamp = int(media["timestampInSec"]["value"])
                date_str = strf_time(timestamp, "%Y-%m-%d")

                dir_name = os.path.join(self.directory_prefix, username, date_str)

                # Create directory if it doesn't exist
                os.makedirs(dir_name, exist_ok=True)

                # New filename format with sequence number
                # Format: 001_YYYY-MM-DD_HH-MM-SS_snapid_username.ext
                sequence_num = str(index).zfill(3)  # 001, 002, 003, etc.

                filename = "{}_{}_{}_{}.{}".format(
                    sequence_num,
                    strf_time(timestamp, "%Y-%m-%d_%H-%M-%S"),
                    snap_id[-8:],  # Use last 8 chars of snap_id to avoid long filenames
                    username,
                    media.get("_ext") or MEDIA_TYPE[media_type],
                )

                if self.dump_json:
                    filename_json = os.path.join(dir_name, filename + ".json")
                    media_json = dict(media)
                    media_json["snapUser"] = snap_user
                    dump_response(media_json, filename_json)

                media_output = os.path.join(dir_name, filename)
                executor.submit(
                    download_url, media_url, media_output, self.sleep_interval
                )

        except KeyboardInterrupt:
            executor.shutdown(wait=False)

        logger.info("[✔] {} stories downloaded".format(username, len(stories)))
        return True
