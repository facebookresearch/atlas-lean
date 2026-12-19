"""The dependency catalog, ``dependencies/index.json``: every article with its status, place and route, and every
typed dependency between them, which the map reads too."""

from __future__ import annotations

import json
import re
from functools import lru_cache
from collections.abc import Mapping
from pathlib import Path

from .. import markdown
from ..graph import Node
from ..status import DECLARATION_LABELS, INVENTORY_STATES, STATES, declaration_command
from .graph_views import INVENTORY_STATUSES, GraphView, ViewNode

SEARCH_SCHEMA = "autoform-dag-search/v1"
#: Readers download the whole catalog, so render notes when it passes this size. Nothing caps how large it may grow.
_SEARCH_INDEX_NOTE_BYTES = 32 * 1024 * 1024

_ALL_STATES = (*STATES, *INVENTORY_STATES)
_PALETTE_KEYS = frozenset(state.key for state in _ALL_STATES)


def _display_status(node: ViewNode) -> str:
    """Return the palette key a node is drawn in: a catalog's inventory status, else its own."""
    inventory = node.catalog == "module" and next(
        (key for key, count in node.status_counts if count and key in INVENTORY_STATUSES),
        None,
    )
    key = inventory or node.status_key or (node.status_counts[0][0] if node.status_counts else "planned")
    return key if key in _PALETTE_KEYS else "planned"


def _declaration_label(node: Node | ViewNode) -> str:
    """The book's caption for a statement, such as "Theorem", which the map shows too."""
    if node.catalog == "module":
        return "Module"
    # A command with no label reads as written; check warns about it.
    command = declaration_command(node.declaration)
    return DECLARATION_LABELS.get(command.casefold()) or command[:1].upper() + command[1:] or "Node"


def _json_text(payload: Mapping[str, object], *, ascii_only: bool = False) -> str:
    return json.dumps(payload, ensure_ascii=ascii_only, sort_keys=True, separators=(",", ":")) + "\n"


def _write_json(
    path: Path, payload: Mapping[str, object], *, byte_count_out: list[int] | None = None, ascii_only: bool = False,
) -> Path:
    text = _json_text(payload, ascii_only=ascii_only)
    if byte_count_out is not None:
        byte_count_out.append(len(text.encode("utf-8")))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        text,
        encoding="utf-8",
        newline="\n",
    )
    return path


# Unbounded: render reads each title for the search index and again for the
# map, and a book can hold more titles than any fixed size would keep.
@lru_cache(maxsize=None)
def _reading_label(text: str) -> dict[str, object] | None:
    """Safe, derived inline text/code/math parts for reading-only controls.

    Read the same captured label through the site's converter, never a source
    pathname. HTML, links, images and attributes are not a label transport.
    Plain labels keep their existing wire bytes and require no conversion.
    """
    if len(text) > 16_384 or not re.search(r"\$|\\\(|\\\[", text):
        return None
    tree = markdown.render_tree(text, allow_html=False)
    if tree is None:
        return None
    body = tree.find("body")
    if body is None:
        return None
    parts: list[list[str]] = []
    has_math = False

    def append(kind: str, value: str | None) -> None:
        if not value:
            return
        if kind == "text" and parts and parts[-1][0] == kind:
            parts[-1][1] += value
        else:
            parts.append([kind, value])

    def read(element: object) -> bool:
        nonlocal has_math
        tag = element.tag
        if tag in {"span", "div"} and element.attrib == {"class": markdown.FORMULA_CLASS}:
            if len(element) or not element.text:
                return False
            has_math = True
            append("math", element.text)
            return True
        if tag == "code" and not element.attrib:
            append("code", "".join(element.itertext()))
            return True
        if tag not in {"body", "p", "em", "strong"} or element.attrib:
            return False
        append("text", element.text)
        for child in element:
            if not read(child):
                return False
            append("text", child.tail)
        return True

    if not read(body) or not has_math or len(parts) > 256:
        return None
    return {"format": "inline-parts-v1", "source": text, "parts": parts}


@lru_cache(maxsize=None)
def _shown_title(text: str) -> str:
    """A title with a Markdown escape as its page's heading shows it: ``foo\\_bar`` reads ``foo_bar``.

    Any other title is returned as written, and so is one with ``reading_title``
    parts, which are bound to its source and already read the escape, one whose
    heading holds a formula, or one whose heading would show nothing.
    """
    if "\\" not in text or len(text) > 16_384 or _reading_label(text) is not None:
        return text
    formulas: list[str] = []
    shown = markdown.page_title(f"# {text}", formula=lambda tex: formulas.append(tex) or tex)
    return text if formulas or not shown else shown


def _summary_led_by(summary: str | None, title: str, shown: str) -> str | None:
    """``summary`` opening with ``shown`` where it opens with ``title`` and then ``.`` or ``:``: the explorer and the
    map drop a summary's opening title by comparing it with the title they are given."""
    if summary and shown != title and summary.startswith(title) and re.match(r"[.:]\s", summary[len(title) :]):
        return shown + summary[len(title) :]
    return summary


def _openable_route(route: object) -> bool:
    """Whether the explorer's ``link()`` surely accepts *route*.

    Render writes relative routes. A route with a control character, a scheme
    or a leading slash may be refused or leave the site, so its row keeps the url.
    """
    if not isinstance(route, str) or not route or re.search(r"[\x00-\x1f\x7f]", route):
        return False
    # The URL parser skips leading spaces before it reads a scheme or a slash.
    return not re.match(r"[A-Za-z][A-Za-z0-9+.-]*:|[/\\]", route.lstrip(" "))


def write_search_index(
    path: Path,
    view: GraphView,
    *,
    context_links: Mapping[str, str],
    metadata: Mapping[str, Mapping[str, object]] | None = None,
    warnings_out: list[str] | None = None,
) -> Path:
    """Write the global search index, its reading/navigation data and every typed dependency.

    Existing search fields retain their meanings. Integrated publication can
    add canonical book routes, authored containment, and compact dependencies.
    A row whose route the reader accepts omits its context ``url``, and only
    container rows carry ``data_url``, since pages name their own graphs.
    Parents and relations can reference positions in the emitted node array;
    the reader also accepts older string endpoints. This retains containment
    and every typed edge without repeating long article identifiers.
    ``warnings_out`` notes when the emitted bytes pass
    ``_SEARCH_INDEX_NOTE_BYTES``, without refusing or trimming anything.
    """
    positions = {node.id: position for position, node in enumerate(view.nodes)}
    nodes: list[dict[str, object]] = []
    for node in view.nodes:
        title = _shown_title(node.title)
        entry: dict[str, object] = {
            "id": node.id,
            "kind": node.kind,
            "status": _display_status(node),
            "title": title,
        }
        # Search matches statements and Lean names as well as titles.
        if node.lean:
            entry["lean"] = node.lean
        if node.summary:
            entry["summary"] = _summary_led_by(node.summary, node.title, title)
        label = _reading_label(node.title)
        if label is not None:
            entry["reading_title"] = label
        # Preserve authored module articles without calling their inventories
        # concrete declarations or inferring proof progress from them.
        if node.catalog == "module":
            entry["catalog"] = node.catalog
        # A scope's status is its least complete statement's, so it also says how many of its statements are fully
        # proved, as the book's "Fully proved" figure says for the whole project.
        if node.statement_count is not None:
            entry["statements"] = node.statement_count
            entry["fully_proved"] = node.fully_proved_count
        if metadata is not None:
            details = metadata.get(node.id, {})
            for key in ("route", "scope", "data_url", "parent", "navigation", "area"):
                value = details.get(key)
                if key == "data_url" and node.kind != "scope":
                    # Every published page names its own graph data, so the reader needs no row's data_url.
                    continue
                if key == "parent" and isinstance(value, str):
                    value = positions.get(value, value)
                if value is not None:
                    entry[key] = value
            if type(details.get("result")) is bool:
                entry["result"] = details["result"]
        # Readers open a row's route and fall back to its url, so a row only needs
        # the url when it has no route the reader would accept.
        if not _openable_route(entry.get("route")):
            entry["url"] = context_links.get(node.id)
        nodes.append(entry)
    payload: dict[str, object] = {
        "nodes": nodes,
        "relations": [
            [positions[edge.source], positions[edge.target], edge.statement_count, edge.proof_count]
            for edge in view.edges
        ],
        "schema": SEARCH_SCHEMA,
    }
    sizes: list[int] = []
    # ASCII text decodes into a one-byte string, half the memory of the two-byte string one symbol forces.
    written = _write_json(
        path, payload, byte_count_out=sizes if warnings_out is not None else None, ascii_only=True,
    )
    if warnings_out is not None and sizes[0] > _SEARCH_INDEX_NOTE_BYTES:
        warnings_out.append(
            f"search index is {sizes[0]:,} bytes; every explorer page downloads it, so first loads slow down "
            f"past {_SEARCH_INDEX_NOTE_BYTES:,} bytes"
        )
    return written


__all__ = [
    "SEARCH_SCHEMA",
    "write_search_index",
]
