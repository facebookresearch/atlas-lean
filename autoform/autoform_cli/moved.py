"""Old addresses and where they lead now: the wiki's move ledger, resolved for render.

The wiki's move ledger, scripts/card-moves.jsonl and the fragments of scripts/card-moves.d/ read as one logical ledger
(docs/graph/cards.md#move-ledger), records every page and folder that moved and every card and statement retired.
`scripts/graph/cards.py moves` checks it and writes build/card-moves.json, its receipt, for the commit being built. This
module reads the ledger and that receipt and replays the ledger's history over the pages render publishes (history()),
so that every old address of a statement page or a folder leads to the published page or folder it is now. Render writes
them into the whole-project map's search.json as "moved" (map_table, map_moved), where the map follows them for an old
#part= or #result=.

Everything here but map_table, map_moved, the Pages base class and head_commit began as a copy of the old site's hook,
which is gone; scripts/graph/test_cards.py tests the replay. head_commit runs the system's git with no configuration
from the environment.
"""

from __future__ import annotations

import hashlib
import json
import os
import posixpath
import re
import stat
import subprocess
from collections import defaultdict
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from urllib.parse import unquote, urlsplit

LEDGER = "scripts/card-moves.jsonl"
# The move ledger's fragments, one per change, read after the frozen file (docs/graph/cards.md#move-ledger).
FRAGMENTS = "scripts/card-moves.d"
# ASCII digits only: a stamp of other digits would sort after every ASCII one.
FRAGMENT_NAME = re.compile(r"([0-9]{8}T[0-9]{6}Z)-[a-z0-9][a-z0-9-]*\.jsonl")
STAMP = "%Y%m%dT%H%M%SZ"
# The receipt of `scripts/graph/cards.py moves`, and the links folder whose digest it records, with its defaults file.
RECEIPT = "build/card-moves.json"
RECEIPT_SCHEMA = "atlas-card-moves/v3"
RECEIPT_KEYS = {"schema", "commit", "ledger_sha256", "annotations_sha256", "cards", "cards_complete", "replacements"}
LINKS = "graph/links"
LINKS_DEFAULTS = "_defaults.json"
# The files of the links folder the rows are read from: a row's own file in the folder of its id's first two digits,
# and a links file of the layout from before that (scripts/graph/fragments.py).
SHARD = re.compile(r"[0-9a-f]{2}")
ROW_FILE = re.compile(r"af_[0-9a-f]{24}\.json")
LEGACY_ROWS = re.compile(r"[^/]+\.jsonl")
SHA256 = re.compile(r"[0-9a-f]{64}")
# In the site source: render's search index, which gives every published page's route and title.
INDEX = "dependencies/index.json"
INDEX_SCHEMA = "autoform-dag-search/v1"
ROOT = "roadmap"
ARTICLE_ID = re.compile(r"af_[0-9a-f]{24}")
COMMIT = re.compile(r"[0-9a-f]{40}")


class CardDataError(ValueError):
    """Card data the site cannot show as it is, so it shows none of it, or moved addresses it cannot keep as they
    are, so it keeps none of them."""


def need(condition: object, reason: str) -> None:
    if not condition:
        raise CardDataError(reason)


def read_index(payload: object) -> dict[str, dict]:
    """Render's search index, by node id: each entry with the published document and anchor its route names."""
    need(isinstance(payload, dict) and payload.get("schema") == INDEX_SCHEMA and isinstance(payload.get("nodes"), list),
         f"render's search index is not {INDEX_SCHEMA}")
    entries = {}
    for entry in payload["nodes"]:
        need(isinstance(entry, dict) and isinstance(entry.get("id"), str) and entry.get("kind") in ("node", "scope")
             and isinstance(entry.get("route"), str), "an index entry has no id, kind or route")
        location, _, fragment = entry["route"].partition("#")
        path = posixpath.normpath(posixpath.join(posixpath.dirname(INDEX), unquote(location)))
        need(not urlsplit(location).scheme and not location.startswith("/") and path.endswith(".html")
             and not path.startswith("../"), f"the route of {entry['id']} leaves the site")
        entries[entry["id"]] = {**entry, "path": path, "fragment": unquote(fragment)}
    return entries


class Pages:
    """The pages render publishes, as the index names them (read_index): which ids are statements, folders of the
    explorer, and folders whose own page render publishes."""

    def __init__(self, entries: dict[str, dict]):
        self.entries = entries

    def leaf(self, node_id: object) -> bool:
        """Whether render publishes ``node_id`` as a statement: a node of the index, but a folder's own page."""
        return (isinstance(node_id, str) and node_id in self.entries and self.entries[node_id]["kind"] == "node"
                and not self.folder_page(node_id))

    def folder(self, node_id: object) -> bool:
        """Whether render publishes ``node_id`` as a folder of the explorer, a scope."""
        return isinstance(node_id, str) and node_id in self.entries and self.entries[node_id]["kind"] == "scope"

    def folder_page(self, node_id: object) -> bool:
        """Whether render publishes the folder ``node_id``'s own page: as a scope, or, for a folder whose folder page
        holds nothing below it, plain or transparent, as a node whose route is that page (`<folder>/index.html`)."""
        if not isinstance(node_id, str) or node_id not in self.entries:
            return False
        entry = self.entries[node_id]
        return entry["kind"] == "scope" or (entry["kind"] == "node" and entry["path"] == f"{ROOT}/{node_id}/index.html")


@dataclass
class Ledger:
    """The logical move ledger (ledger_files, read_ledger): its rows in order, each ("page", old, new), ("folder", old,
    new), ("card", card, folder, replaced_by) or ("statement", statement, page, replaced_by); each retired card's last
    address and replacement; and each retired statement's."""

    rows: list[tuple[str, ...]] = field(default_factory=list)
    retired: dict[str, tuple[str, str]] = field(default_factory=dict)
    statements: dict[str, tuple[str, str]] = field(default_factory=dict)


def valid_address(value: object) -> bool:
    """A page's or folder's node id: a relative path below roadmap/, without `.md`, `.` or `..` parts; the predicate
    scripts/graph/cards.py's valid_address applies to the ledger's rows and to the cards its receipt lists."""
    return (isinstance(value, str) and bool(value) and not value.startswith("/") and not value.endswith(".md")
            and all(part and part not in (".", "..") for part in value.split("/")))


def ledger_files(root: Path) -> list[tuple[str, bytes]]:
    """The move ledger's files in the checkout ``root``, each read once, in its logical order, by path in the
    repository: the frozen scripts/card-moves.jsonl, which must be a regular file, then each fragment of
    scripts/card-moves.d/ in byte order of name, a missing or empty folder holding none. Every entry of that folder is
    a regular file named <YYYYMMDDTHHMMSSZ>-<slug>.jsonl, its stamp a real UTC time, holding UTF-8 with at least one
    row; anything else is a CardDataError, as is a missing frozen file (no empty ledger).
    scripts/graph/card_moves.py reads the ledger the same way, and a test holds the two to one result."""
    frozen = root / LEDGER
    try:
        found = os.lstat(frozen)
    except FileNotFoundError as error:
        raise CardDataError(f"there is no {LEDGER}") from error
    need(stat.S_ISREG(found.st_mode), f"{LEDGER}: no regular file")
    files = [(LEDGER, frozen.read_bytes())]
    folder = root / FRAGMENTS
    try:
        found = os.lstat(folder)
    except FileNotFoundError:
        return files
    need(stat.S_ISDIR(found.st_mode), f"{FRAGMENTS} is no folder")
    for name in sorted(os.listdir(folder), key=os.fsencode):
        path = f"{FRAGMENTS}/{name}"
        match = FRAGMENT_NAME.fullmatch(name)
        need(match is not None, f"{path}: not a fragment; a fragment is a file named <YYYYMMDDTHHMMSSZ>-<slug>.jsonl")
        try:
            datetime.strptime(match.group(1), STAMP)
        except ValueError as error:
            raise CardDataError(f"{path}: not a fragment; {match.group(1)} is no UTC time") from error
        need(stat.S_ISREG(os.lstat(folder / name).st_mode), f"{path}: no regular file")
        data = (folder / name).read_bytes()
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError as error:
            raise CardDataError(f"{path}: not UTF-8") from error
        need(any(line.strip() for line in text.splitlines()), f"{path}: no row; a fragment holds at least one")
        files.append((path, data))
    return files


def ledger_digest(files: list[tuple[str, bytes]]) -> str:
    """The digest of the ledger's files as read (ledger_files), as `scripts/graph/cards.py moves` records it in an
    `atlas-card-moves/v3` receipt (card_moves.digest there): sha256 over each file, in logical order, as its path in
    the repository, a NUL, its length in bytes in decimal, a NUL and its bytes."""
    digest = hashlib.sha256()
    for path, data in files:
        digest.update(path.encode() + b"\0" + str(len(data)).encode() + b"\0" + data)
    return digest.hexdigest()


def read_ledger(parts: str | list[tuple[str, str]]) -> Ledger:
    """The rows of the logical ledger ``parts``, each file's path and text in its logical order (a text alone is the
    frozen file's), each file read on its own, line by line, and each row named by its file and line. A page or folder
    address moves once, an article moves into an address once, and a card or a statement is retired once; a folder may
    be the last address of several retired cards, and a page of several retired statements, each replaced in place by
    the next, in the ledger's order (docs/graph/cards.md#move-ledger), but an address is never both moved and retired, save a
    retired statement's page that its final replacement moves away from as a page, or that what the retirements before
    the move replace it with moves away from as a folder (the folder page alone: each child that moves has a row of its
    own), never both, nor a card's and a statement's: an address has one owner, as scripts/graph/cards.py's check_moves
    requires."""
    ledger = Ledger()
    moved: set[tuple[str, str]] = set()
    page_moved: dict[str, str] = {}
    folder_moved: dict[str, tuple[int, str]] = {}
    retire_pos: dict[str, tuple[int, str]] = {}
    # Each article moved into each address, by kind: two such moves would make its history branch.
    arrived: set[tuple[str, str, str]] = set()
    claims: dict[str, dict[str, list[tuple[str, str]]]] = {"card": defaultdict(list), "statement": defaultdict(list)}
    lines = [(path, number, line) for path, text in ([(LEDGER, parts)] if isinstance(parts, str) else parts)
             for number, line in enumerate(text.splitlines(), 1)]
    for position, (path, number, line) in enumerate(lines):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except json.JSONDecodeError as error:
            raise CardDataError(f"{path}:{number}: not JSON") from error
        need(isinstance(row, dict), f"{path}:{number}: not an object")
        kind = next((kind for kind in ("page", "folder") if set(row) == {kind, "to", "article_id"}), None)
        if kind is not None:
            need(valid_address(row[kind]) and valid_address(row["to"]) and (kind, row[kind]) not in moved
                 and isinstance(row["article_id"], str), f"{path}:{number}: a malformed or repeated {kind} row")
            need((kind, row["article_id"], row["to"]) not in arrived,
                 f"{path}:{number}: {row['article_id']} moves into {row['to']} a second time; an article moves into "
                 "an address once")
            moved.add((kind, row[kind]))
            if kind == "page":
                page_moved[row[kind]] = row["article_id"]
            else:
                folder_moved[row[kind]] = (position, row["article_id"])
            arrived.add((kind, row["article_id"], row["to"]))
            ledger.rows.append((kind, row[kind], row["to"]))
        elif set(row) == {"statement", "page", "replaced_by"}:
            need(all(isinstance(row[key], str) and ARTICLE_ID.fullmatch(row[key])
                     for key in ("statement", "replaced_by")) and valid_address(row["page"])
                 and row["statement"] not in ledger.statements and row["statement"] not in ledger.retired,
                 f"{path}:{number}: a malformed statement retirement row, or a repeated one")
            ledger.statements[row["statement"]] = (row["page"], row["replaced_by"])
            retire_pos[row["statement"]] = (position, row["replaced_by"])
            ledger.rows.append(("statement", row["statement"], row["page"], row["replaced_by"]))
            claims["statement"][row["page"]].append((row["statement"], row["replaced_by"]))
        else:
            need(set(row) == {"card", "folder", "replaced_by"} and valid_address(row["folder"])
                 and isinstance(row["card"], str) and isinstance(row["replaced_by"], str)
                 and row["card"] not in ledger.retired and row["card"] not in ledger.statements,
                 f"{path}:{number}: not a page, folder or retirement row, or a repeated one")
            ledger.retired[row["card"]] = (row["folder"], row["replaced_by"])
            retire_pos[row["card"]] = (position, row["replaced_by"])
            ledger.rows.append(("card", row["card"], row["folder"], row["replaced_by"]))
            claims["card"][row["folder"]].append((row["card"], row["replaced_by"]))
    folders = {folder for folder, _ in ledger.retired.values()}
    through = {**ledger.retired, **ledger.statements}
    for statement, (page, _) in sorted(ledger.statements.items()):
        at = statement
        seen = {at}
        while at in through:
            at = through[at][1]
            if at in seen:
                at = None
                break
            seen.add(at)

        def replacement_before(limit: int) -> str | None:
            """What the retirements before the row at ``limit`` replace the statement with, or None."""
            seen_at, cur = {statement}, statement
            while cur in retire_pos and retire_pos[cur][0] < limit:
                cur = retire_pos[cur][1]
                if cur in seen_at:
                    return None
                seen_at.add(cur)
            return None if cur == statement else cur

        need(page not in page_moved or page not in folder_moved,
             f"{LEDGER}: {page} is the last address of the retired statement {statement}, and moved both as a page "
             "and as a folder; an address has one owner")
        page_conflict = page in page_moved and (at is None or page_moved[page] != at)
        # A folder may move away as what the retirements before its move lead to (scripts/graph/card_moves.py,
        # handovers).
        folder_conflict = page in folder_moved and (
            at is None or replacement_before(folder_moved[page][0]) != folder_moved[page][1])
        need(not page_conflict and not folder_conflict and page not in folders,
             f"{LEDGER}: {page} is the last address of the retired "
             f"statement {statement}, and moved or was a retired card's too; an address has one owner")
    for kind, at_address in claims.items():
        for address, found in sorted(at_address.items()):
            for (one, successor), (two, _) in zip(found, found[1:]):
                need(successor == two, f"{LEDGER}: {address} is the last address of the retired {kind} {one}, replaced "
                     f"by {successor}, and of {two}; an address has one owner, so each retirement there is replaced in "
                     "place by the next")
    return ledger


def parent(address: str) -> str:
    return address.rsplit("/", 1)[0] if "/" in address else ROOT


def ancestors(address: str):
    """The folders above ``address``, nearest first, the roadmap's own last."""
    while address != ROOT:
        address = parent(address)
        yield address


def history(ledger: Ledger, pages: Pages, replacements: dict[str, tuple[str, str]],
            served: frozenset[str] = frozenset()) -> dict[tuple[str, str], str]:
    """Every address the ledger's history gave a statement page or a folder and the site no longer publishes, by
    kind (`page` or `folder`) and address, with the published statement or folder it leads to now.

    The rows are replayed backwards from the pages the site publishes, so that every address is followed through
    every row after it, in order. Each page or folder row puts its old address in the place of its new one. A folder
    row moves the folder alone: each page and folder inside it that moved has its own row
    (docs/graph/cards.md#move-ledger), so no address is inferred from what a folder holds, and a page added to a folder
    after it moved gets no old address. A retired card's folder that is gone leads to the folder of the live card
    its replacements end at, and a retired statement's page that is gone to the live statement page or folder page
    its replacements end at, through any retirement on the way, as scripts/graph/cards.py follows them; ``replacements``
    gives each of those, by id, with its kind and node (the receipt's). A folder that held a moved address and is
    gone with no row of its own leads where its nearest enclosing folder led at that point, an inferred fallback.

    The replay keeps two things apart: what held each folder address at each point of the history, a binding, and
    the route each old folder address keeps. What a folder row or a card's retirement says is a folder's route, and
    no fallback replaces it, whatever their order; a fallback is the route of a folder no row speaks of, the one taken
    first in the history. A fallback is bound to the binding it was taken from, the folder that held the address
    above it at that point, which a row may say later in the replay: a card's retirement says it of the folder the
    card was, which no folder row moves in or out (an address has one owner), so the fallback in place at the card's
    folder becomes what the retirement says, and every fallback bound to it, at any depth, follows. A folder row
    changes what holds its two addresses: a fallback below them bound after the change keeps what it was bound to,
    and holds its folder no longer before the change, where the folder is bound again, when needed, to what held the
    address then (release). So a fallback never follows a later or earlier holder of its parent's path. An address the
    rows lead to no published page or folder is an error. A retired statement's address that holds its replacement, a
    statement in place, is kept too, leading to itself: redirects() keeps only the route the replacement does not
    have itself; held by another article, it is an error.

    A folder whose own page render publishes is there at every point of the replay: a scope, and a folder whose
    folder page holds nothing below it, such as one left when everything below it moved away, which render indexes as
    a node at its own page (Pages.folder_page), plain or transparent; and so is a folder of ``served``, whose folder
    page the site source has, so that MkDocs serves it, though render's index does not list it. Each keeps its own
    address, so no route is inferred or kept for it, and its page is never written over. A folder of either of the last
    two kinds, a page-only folder, holds its own address but not those above it: the search for the gone folders above
    an address a row leaves goes on past it (enclosed), so that a gone folder keeps a route though a page-only folder
    is left below it. What is bound to a page-only folder that render indexes leads to its page, which the notices
    link to and the explorer selects; what is bound to one of ``served``, which the explorer cannot select, leads where
    the nearest folder above it whose page render publishes leads, an explorer fallback. A retired card's or
    statement's final replacement may be a folder whose own page render publishes either way; one render publishes no
    page for, of any kind, is an error."""
    where = {("page", node_id): node_id for node_id in pages.entries if pages.leaf(node_id)}
    found: dict[tuple[str, str], str] = {}
    # The last addresses of retired statements, which may hold their replacement in place.
    retired_pages: set[str] = set()
    # Every binding of a folder address, by number: a published folder, what a row said, or a fallback, each with the
    # binding it was taken from, or what it leads to.
    bindings: list[tuple[int | None, str | None]] = []

    def bind(source: int | None = None, endpoint: str | None = None) -> int:
        bindings.append((source, endpoint))
        return len(bindings) - 1

    def resolve(number: int) -> str:
        while bindings[number][1] is None:
            number = bindings[number][0]
        return bindings[number][1]

    # The binding that holds each folder address at this point of the replay, the folders it holds by a fallback, and
    # the bindings that are fallbacks.
    holding = {node_id: bind(endpoint=node_id) for node_id in pages.entries if pages.folder_page(node_id)}
    # The bindings of the page-only folders: each holds its own address, and the search for gone folders above an
    # address goes on past it (enclosed). A folder of ``served`` is bound, shallowest first, to what holds the nearest
    # folder above it, so that what is bound to it leads to a page the explorer can select.
    page_only = {number for node_id, number in holding.items() if not pages.folder(node_id)}
    for folder in sorted(served - holding.keys(), key=lambda folder: (folder.count("/"), folder)):
        above = next((above for above in ancestors(folder) if above in holding), None)
        if above is not None:
            holding[folder] = bind(holding[above])
            page_only.add(holding[folder])
    inferred: set[str] = set()
    fallbacks: set[int] = set()
    # The binding that gives each old folder address its route, and the folders whose route a row said.
    route: dict[str, int] = {}
    claimed: set[str] = set()

    def replacement(what: str, article: str) -> str:
        """The node a retired card's or statement's replacements end at: a card's through retired cards, to a
        published folder; a statement's through any retirement, to a published statement page or folder."""
        through = ledger.retired if what == "card" else {**ledger.retired, **ledger.statements}
        seen = {article}
        while article in through:
            article = through[article][1]
            need(article not in seen, f"{LEDGER}: the replacements of a retired {what} go round")
            seen.add(article)
        need(article in replacements, f"{LEDGER}: a retired {what}'s replacements end at {article}, which {RECEIPT} "
             "does not list")
        kind, node = replacements[article]
        need((kind == "folder" or what == "statement")
             and (pages.leaf(node) if kind == "page" else pages.folder_page(node)),
             f"{LEDGER}: a retired {what}'s replacements end at {article}, whose {kind} {node} the site does not "
             "publish")
        return node

    def enclosed(address: str) -> None:
        """The folders that held ``address`` at this point: one that is gone is bound to the nearest one above it that
        is not, a fallback, farthest first, so that each is bound to the one above it; the first fallback of a folder
        whose route no row said is its route, until an earlier one. A page-only folder binds the gone folders below
        it, and the search goes on above it."""
        missing = []
        for above in ancestors(address):
            if above in holding:
                source = holding[above]
                for folder in reversed(missing):
                    source = holding[folder] = bind(source)
                    fallbacks.add(source)
                    inferred.add(folder)
                    if folder not in claimed:
                        route[folder] = source
                if holding[above] not in page_only:
                    return
                missing = []
                continue
            missing.append(above)
        raise CardDataError(f"{LEDGER}: {address} is in no published folder")

    def release(folder: str) -> None:
        """What holds ``folder`` changes at this point, as a folder row moves a folder into it or out of it: every gone
        folder below that a fallback resting on its binding holds, directly or through other fallbacks, is held by
        nothing from here, so that what held its parent before is found again when needed. A folder a row said, or one
        the site has, is no fallback and stops it; routes taken stay."""
        number = holding.get(folder)
        for below in sorted(other for other in inferred if other.startswith(f"{folder}/")):
            source = holding[below]
            while source in fallbacks and source != number:
                source = bindings[source][0]
            if source == number:
                del holding[below]
                inferred.discard(below)

    def say(folder: str, number: int) -> None:
        """What a row says of ``folder``: binding ``number`` holds it at this point and is its route."""
        holding[folder] = route[folder] = number
        claimed.add(folder)
        inferred.discard(folder)

    for row in reversed(ledger.rows):
        if row[0] == "page":
            _, old, new = row
            need(("page", new) in where, f"{LEDGER}: the page {old} leads to {new}, which is no published statement")
            where[("page", old)] = found[("page", old)] = where.pop(("page", new))
            enclosed(old)
        elif row[0] == "folder":
            # A folder row moves the folder alone: each page and folder inside it that moved has its own row, and a
            # page added to the folder later has none, so it gets no old address. Undone, the folder's arrival leaves
            # its new address to whatever held it before.
            _, old, new = row
            need(new in holding, f"{LEDGER}: the folder {old} leads to {new}, which is no published folder")
            release(new)
            inferred.discard(new)
            arrival = holding.pop(new)
            if old in holding:
                release(old)
            say(old, bind(arrival))
            enclosed(old)
        elif row[0] == "card":
            # A retired card's folder leads to its replacement unless what a later row said, the card's replacement in
            # place among them, is in place there; a fallback is not, and becomes the replacement, with every fallback
            # bound to it.
            _, card, folder, _ = row
            if folder in inferred:
                bindings[holding[folder]] = (None, replacement("card", card))
                fallbacks.discard(holding[folder])
                say(folder, holding[folder])
            elif folder not in holding:
                say(folder, bind(endpoint=replacement("card", card)))
            enclosed(folder)
        else:
            # A statement retired at its last address: both routes it may have had, its box on its folder's page and
            # a page of its own, lead to its final replacement, a statement page or a folder page; unless that lives
            # at the address itself, as a statement.
            _, statement, page, _ = row
            successor = replacement("statement", statement)
            # A statement live at the address at this point is the replacement, in place, or another article's.
            need(where.get(("page", page), successor) == successor,
                 f"{LEDGER}: the last address {page} of the retired statement {statement} is another article's")
            where[("page", page)] = found[("page", page)] = successor
            retired_pages.add(page)
            enclosed(page)
    for page in sorted(retired_pages):
        need(not pages.leaf(page) or found[("page", page)] == page,
             f"{LEDGER}: the last address {page} of a retired statement is another article's")
    found.update({("folder", folder): resolve(number) for folder, number in route.items()})
    return {key: endpoint for key, endpoint in found.items()
            if not (pages.leaf(key[1]) if key[0] == "page" else pages.folder_page(key[1]) or key[1] in served)
            or (key[0] == "page" and key[1] in retired_pages)}


def left_address(row: tuple[str, ...]) -> str:
    """The address a row of the ledger leaves: a move's old address, a retirement's last one."""
    return row[1] if row[0] in ("page", "folder") else row[2]


def served_folders(ledger: Ledger, pages: Pages, served_page: Callable[[str], bool]) -> frozenset[str]:
    """The folders the history can ask about, one a row names or one above an address a row names, whose folder page
    the site source has (``served_page``, from a folder's address) though render publishes no page of its own for it
    (Pages.folder_page)."""
    candidates: set[str] = set()
    for row in ledger.rows:
        for address in (row[1:3] if row[0] in ("page", "folder") else row[2:3]):
            if row[0] in ("folder", "card"):
                candidates.add(address)
            candidates.update(ancestors(address))
    return frozenset(folder for folder in candidates
                     if folder != ROOT and not pages.folder_page(folder) and served_page(folder))


def routes(ledger: Ledger, pages: Pages, replacements: dict[str, tuple[str, str]],
           served_page: Callable[[str], bool]) -> tuple[dict[tuple[str, str], str], frozenset[str]]:
    """history() of the ledger, with the folders of served_folders, and those folders: what redirects() keeps, and
    what scripts/graph/cards.py's check of a change says of an emptied folder whose folder page it removes."""
    served = served_folders(ledger, pages, served_page)
    return history(ledger, pages, replacements, served), served


# The system's git, found only in /usr/bin or /bin, with no configuration but the repository's own and no replacement
# object: what HEAD names cannot depend on the environment render runs in. The program is named "git", as every
# module but lean_probe names the programs it starts (autoform/tests/test_lean_boundary.py).
_GIT_ENV = {"PATH": "/usr/bin:/bin", "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_NO_REPLACE_OBJECTS": "1", "GIT_TERMINAL_PROMPT": "0", "LC_ALL": "C"}


def head_commit(root: Path) -> str | None:
    try:
        commit = subprocess.run(["git", "--no-replace-objects", "-c", "core.useReplaceRefs=false",
                                 "-C", str(root), "rev-parse", "HEAD"], check=True, capture_output=True, text=True,
                                env=_GIT_ENV).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None
    return commit if COMMIT.fullmatch(commit) else None


def read_json(path: Path, name: str) -> object:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except ValueError as error:  # not UTF-8, or not JSON
        raise CardDataError(f"{name} is not JSON: {error}") from error


def links_digest(links: Path) -> str:
    """The digest of the links folder ``links`` as `scripts/graph/cards.py moves` records it (links_digest there), from
    the files, unparsed: sha256 over each regular file the rows are read from, a row's own file
    (`<id[3:5]>/<id>.json`, below a real folder) or, from before the rows had files of their own, a `*.jsonl` file,
    and over the defaults file, in sorted order of their paths below the folder, each as that path, a NUL, its length
    in bytes (`-` for a defaults file that is no regular file), a NUL and its bytes."""
    files: dict[str, bytes | None] = {}
    for entry in list(os.scandir(links)) if links.is_dir() else []:
        if LEGACY_ROWS.fullmatch(entry.name) and entry.is_file(follow_symlinks=False):
            files[entry.name] = Path(entry.path).read_bytes()
        elif SHARD.fullmatch(entry.name) and entry.is_dir(follow_symlinks=False):
            for row in list(os.scandir(entry.path)):
                if (ROW_FILE.fullmatch(row.name) and row.name[3:5] == entry.name
                        and row.is_file(follow_symlinks=False)):
                    files[f"{entry.name}/{row.name}"] = Path(row.path).read_bytes()
    try:
        found = os.lstat(links / LINKS_DEFAULTS)
    except FileNotFoundError:
        pass
    except OSError:
        files[LINKS_DEFAULTS] = None
    else:
        files[LINKS_DEFAULTS] = (links / LINKS_DEFAULTS).read_bytes() if stat.S_ISREG(found.st_mode) else None
    digest = hashlib.sha256()
    for name in sorted(files):
        data = files[name]
        digest.update(os.fsencode(name) + b"\0" + (b"-" if data is None else str(len(data)).encode()) + b"\0"
                      + (data or b""))
    return digest.hexdigest()


def read_receipt(root: Path, ledger: list[tuple[str, bytes]]) -> tuple[dict[str, str], bool,
                                                                       dict[str, tuple[str, str]]]:
    """The cards the ledger check lists, by id, with their folders, whether it lists them all, and the live article
    each retirement ends at, by id, with its kind and node, from its receipt,
    build/card-moves.json, when that is a well-formed `atlas-card-moves/v3` receipt of the commit being built, of
    ``ledger``, the move ledger's files as read (ledger_files), and of the links folder as it is now; a
    CardDataError otherwise. The digests show that the receipt refers to the current inputs, not that its contents
    are right: the job that makes it is trusted."""
    path = root / RECEIPT
    need(path.is_file(), f"there is no {RECEIPT} (the ledger check writes none when the ledger is invalid)")
    receipt = read_json(path, RECEIPT)
    need(isinstance(receipt, dict) and set(receipt) == RECEIPT_KEYS and receipt["schema"] == RECEIPT_SCHEMA,
         f"{RECEIPT} is not a receipt of {RECEIPT_SCHEMA}")
    commit = head_commit(root)
    need(commit is not None and receipt["commit"] == commit, f"{RECEIPT} is not the ledger check of the commit being "
         "built")
    need(isinstance(receipt["ledger_sha256"], str) and SHA256.fullmatch(receipt["ledger_sha256"])
         and receipt["ledger_sha256"] == ledger_digest(ledger),
         f"{RECEIPT} is the check of another move ledger than the one being built")
    need(isinstance(receipt["annotations_sha256"], str) and SHA256.fullmatch(receipt["annotations_sha256"])
         and receipt["annotations_sha256"] == links_digest(root / LINKS),
         f"{RECEIPT} is the check of other annotations than {LINKS}/ as it is now")
    cards = receipt["cards"]
    need(isinstance(cards, dict) and all(isinstance(card, str) and ARTICLE_ID.fullmatch(card) and valid_address(folder)
                                         for card, folder in cards.items())
         and len(set(cards.values())) == len(cards) and isinstance(receipt["cards_complete"], bool),
         f"{RECEIPT}'s cards are not a list of card ids and their folders, one card a folder")
    replacements = receipt["replacements"]
    need(isinstance(replacements, dict)
         and all(isinstance(article, str) and ARTICLE_ID.fullmatch(article) and isinstance(found, dict)
                 and set(found) == {"kind", "node"} and found["kind"] in ("page", "folder")
                 and valid_address(found["node"])
                 for article, found in replacements.items())
         and len({found["node"] for found in replacements.values()}) == len(replacements),
         f"{RECEIPT}'s replacements are not a list of article ids and their pages or folders, one article an address")
    return cards, receipt["cards_complete"], {article: (found["kind"], found["node"])
                                              for article, found in replacements.items()}


def map_table(found: Mapping[tuple[str, str], str], pages: Pages) -> dict[str, dict[str, str]]:
    """The whole-project map's "moved", from history()'s ``found``: ``folders``, each old folder address with the
    published folder it leads to now, and ``pages``, each old statement address with the published statement page or
    folder it leads to now, but for one that the nearest moved folder above it already leads to (that folder's new
    address followed by the rest of the old one). An old address that names a published node now, or that leads to
    itself, is in neither: the map knows it as it is, as the explorer's rewrite table leaves it."""
    rewritten = {key: endpoint for key, endpoint in found.items() if key[1] != endpoint and key[1] not in pages.entries}
    folders = {address: endpoint for (kind, address), endpoint in sorted(rewritten.items()) if kind == "folder"}
    moved_pages: dict[str, str] = {}
    for (kind, address), endpoint in sorted(rewritten.items()):
        if kind != "page":
            continue
        above = next((folder for folder in ancestors(address) if folder in folders), None)
        if above is None or folders[above] + address[len(above):] != endpoint:
            moved_pages[address] = endpoint
    return {"folders": folders, "pages": moved_pages}


def map_moved(root: Path, index: object, served_page: Callable[[str], bool]) -> dict[str, dict[str, str]] | None:
    """The map's "moved" (map_table) for the checkout ``root``: its move ledger, checked against its receipt
    (read_receipt), replayed over render's search index ``index`` (the payload of dependencies/index.json), with the
    folders whose folder page the site source has (``served_page``, a folder's address to whether it does), by
    routes(). None when the checkout has no move ledger, so that nothing moved; a CardDataError,
    or another error, when the ledger, its receipt or its history cannot be read, which the caller reports."""
    if not os.path.lexists(root / LEDGER):
        return None
    pages = Pages(read_index(index))
    files = ledger_files(root)
    _, _, replacements = read_receipt(root, files)
    ledger = read_ledger([(path, data.decode("utf-8")) for path, data in files])
    found, _ = routes(ledger, pages, replacements, served_page)
    return map_table(found, pages)
