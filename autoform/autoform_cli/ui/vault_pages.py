"""How the vault's pages read: where the book put each article, which of its pages read as typed, and where each
chapter's narrative places its statements, with the warnings about the pages.

Render publishes no page. It reads them as the book read them, because the dependency catalog and the map still name
each article by the address the book gave it (its route), and list the articles in the book's reading order, which
the narratives decide. ``autoform check`` reports the same warnings.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path

from .._fs import relative as _relative
from .._fs import resolve as _resolve
from ..annotations import LINKS_DIR
from ..graph import Graph, _containers, unpublished_setting_issues
from ..markdown import (
    PAGE_HEADER,
    PAGE_SUFFIXES,
    published_page,
    quoted_destinations,
    statement_and_notes,
    statement_code,
)
from . import _page_pool
from .book_order import _chapter_layout, _chapter_stretches
from .graph_pages import is_card
from .page_links import _anchored_links, _rewrite_links
from .publishable import publishable_article
from ..status import topological_order

#: The images a page may show.
_IMAGE_SUFFIXES = frozenset({".avif", ".bmp", ".gif", ".ico", ".jpeg", ".jpg", ".png", ".webp"})
#: The files a link may name besides the vault's Markdown pages, which keeps its target: a browser shows these, or
#: offers to save them, and runs nothing in them. A link to any other file keeps only its text.
_STATIC_SUFFIXES = _IMAGE_SUFFIXES | {".pdf", ".bib", ".csv", ".json", ".lean", ".tex", ".txt"}


@dataclass(frozen=True, slots=True)
class _Publication:
    """How the vault's pages read, and the warnings about them."""

    groups: dict[str, list[str]]
    #: Where each node is published: its page, and its anchor there.
    targets: dict[str, tuple[Path, str]]
    #: Each chapter's statements its narrative places, by the chapter's page, in the order it places them. A chapter
    #: that reads as typed places none.
    slots: dict[Path, list[str]]
    #: What keeps the pages from reading as written, and the other warnings about them.
    warnings: list[str]


def _group_nodes(graph: Graph) -> dict[str, list[str]]:
    """Group formalizable leaves and module catalogs under their nearest containing article.

    Graph views deliberately roll a subtree up to its top-level scope. The book
    is different: a statement belongs where the author placed its nearest
    narrative container, so nested sections remain real book sections.
    """
    grouped: dict[str, list[str]] = {}
    containers = _containers(graph)
    for node_id in topological_order(graph):
        node = graph.nodes[node_id]
        if not is_card(node, containers):
            continue
        group = node.parent or "roadmap"
        grouped.setdefault(group, []).append(node_id)
    return grouped


def _group_page(group: str) -> Path:
    """Where a milestone's consolidated chapter lives in the book."""
    return Path("roadmap/README.md") if group in {"", "roadmap"} else Path("roadmap") / group / "README.md"


def _anchor(node_id: str, group: str) -> str:
    """A stable in-page anchor for a node, unique within its chapter."""
    prefix = f"{group}/" if group else ""
    remainder = node_id[len(prefix) :] if prefix and node_id.startswith(prefix) else node_id
    return remainder.replace("/", "-")


def _publication(
    graph: Graph,
    blueprint: Path,
    snapshot: dict[Path, bytes],
    *,
    destination: Path,
    unpublished: tuple[Path, ...] = (),
) -> _Publication:
    """How the pages of ``graph`` read from ``snapshot``, the bytes render captured by path, and the warnings about
    them: each page's, named by its node or its file.

    Every page an author wrote is untrusted, so each is read as
    :func:`~autoform_cli.ui.publishable.publishable_article` reads it once its links point where the book put their
    targets, and reads as typed when that function reports anything. Links resolve relative to pages, so
    ``destination`` need only be where the book would be; check passes the blueprint itself.
    """

    # Statements are cards on their milestone's page, the way a blueprint chapter carries many statements in
    # sequence. Each keeps an anchor so every cross-reference still lands on the statement itself.
    groups = _group_nodes(graph)
    containers = _containers(graph)
    group_pages = {group: destination / _group_page(group) for group in groups}
    targets = {
        node_id: (group_pages[group], _anchor(node_id, group))
        for group, node_ids in groups.items()
        for node_id in node_ids
    }
    targets.update(
        {
            node_id: (destination / _relative(node.path, blueprint), "")
            for node_id, node in graph.nodes.items()
            if node_id in containers or (not node.formalizable and node.catalog is None)
        }
    )
    node_sources = {_resolve(node.path): node_id for node_id, node in graph.nodes.items()}

    chapters = {page: group for group, page in group_pages.items()}
    warnings: list[str] = []
    slots: dict[Path, list[str]] = {}
    # A link to a file the book has no page or copy of keeps only its text: the annotations, which the graph reads,
    # a file of a kind a browser could run as the site's own page, and a page that is not UTF-8.
    left_out = frozenset(
        _resolve(source)
        for source in snapshot
        if _relative(source, blueprint).parts[0].casefold() == LINKS_DIR
        or (source.suffix not in PAGE_SUFFIXES and source.suffix.lower() not in _STATIC_SUFFIXES)
        or (source.suffix in PAGE_SUFFIXES and not _is_utf8(snapshot[source]))
    )
    # A chapter's leaves are all on its page, and pages link the same files again and again, so each page's links
    # are built, and each linked path resolved, once for the whole vault.
    page_links: dict[Path, Mapping[str, str]] = {}
    resolved: dict[str, Path] = {}
    reader: _page_pool.Reader | None = None

    def rewrite(text: str, source: Path, page: Path) -> tuple[str, list[str]]:
        """``text`` with its links pointing where the book put their targets, and the links it drops."""

        links = page_links.get(page)
        if links is None:
            links = page_links[page] = _anchored_links(targets, page, extension=".md")
        dropped: list[str] = []
        rewritten = _rewrite_links(
            text,
            source_dir=source.parent,
            page=page,
            blueprint=blueprint,
            destination=destination,
            node_sources=node_sources,
            targets=targets,
            left_out=left_out,
            unpublished=unpublished,
            dropped=dropped,
            links=links,
            resolved=resolved,
        )
        return rewritten, dropped

    def published(text: str, source: Path, page: Path, *, whole: bool = True) -> tuple[str, tuple[str, ...]]:
        """How the page ``text`` reads, or the part of ``page`` it is unless ``whole``, and what keeps it from
        reading as written. A chapter's narrative has render's statements set between its lines, so each stretch
        between them is read too, as it sits there, and its slots place its statements. Its notation goes straight
        to the warnings."""

        # Both branches call _read_page from this frame, where the reader
        # measures the recursion headroom its workers match.
        prepared = reader.take(text, source, page) if reader is not None else None
        if prepared is None:
            rewritten, dropped = rewrite(text, source, page)
            page_text, found, notation = _read_page(rewritten)
        else:
            rewritten, dropped, read = prepared
            page_text, found, notation = read if read is not None else _read_page(rewritten)
        group = chapters.get(page) if whole else None
        breaks: dict[int, str] = {}
        if group is not None:
            # Without the header, each line is where the author wrote it.
            narrative = page_text.removeprefix(PAGE_HEADER)
            layout = _chapter_layout(
                group, groups[group], narrative, graph=graph, blueprint=blueprint, node_sources=node_sources,
                targets=targets,
            )
            breaks = layout[1]
            for stretch in _chapter_stretches(narrative, *layout):
                found += _read_page(stretch)[1]
        found = tuple(dict.fromkeys(found))
        label = node_sources.get(_resolve(source)) or _relative(source, blueprint).as_posix()
        warnings.extend(f"{label}: {issue}" for issue in (*found, *notation))
        warnings.extend(
            f"{label}: links to {target!r}, which is hidden or in a folder the site leaves out, so the site keeps "
            "only the link's text"
            for target in dict.fromkeys(dropped)
        )
        if found and source.parent == blueprint and source.name == "README.md":
            # The landing page takes only the title and the lead, and escapes both.
            warnings.append(f"{label}: the landing page shows only its title and lead, as text")
        elif found:
            warnings.append(f"{label}: the site shows it as typed until these are fixed")
        else:
            if group is not None:
                slots[page] = [breaks[index] for index in sorted(breaks)]
            # The graph keeps each link a line read alone finds (#325), so where the site reads past a quote, only
            # this warning says so. A statement render sets on a slot line is raw HTML.
            warnings.extend(f"{label}: {link.warning}" for link in quoted_destinations(rewritten, breaks=breaks))
        return page_text, found

    # The captured bytes, the state the graph describes once capture checks it.
    pages = [(node_id, node, snapshot[node.path]) for node_id, node in graph.nodes.items() if node.path in snapshot]
    reader = _page_pool.reader(
        ((captured.decode("utf-8"), node.path, targets[node_id][0]) for node_id, node, captured in pages),
        rewrite,
        articles=len(pages),
        read=publishable_article,
    )
    coded: list[str] = []
    try:
        for node_id, node, captured in pages:
            leaf = (node.formalizable or node.catalog is not None) and node_id not in containers
            text, found = published(captured.decode("utf-8"), node.path, targets[node_id][0], whole=not leaf)
            if not found:
                # Only a page shown as written has headings to compare with the loader's.
                warnings.extend(node.site_heading_warnings)
            if leaf and not found and node.catalog is None:
                # Code in a statement is Lean or notes the reader gets in place of mathematics (#598).
                code = statement_code(statement_and_notes(text)[0])
                if code:
                    coded.append(f"{node_id} ({code})")
        # The vault's other pages, read as the articles are.
        for source in sorted(snapshot):
            relative = _relative(source, blueprint)
            if (
                _resolve(source) in node_sources
                or source.suffix not in PAGE_SUFFIXES
                or relative.parts[0].casefold() == LINKS_DIR
            ):
                continue
            try:
                written = snapshot[source].decode("utf-8")
            except UnicodeDecodeError:
                warnings.append(
                    f"{relative.as_posix()}: is not UTF-8 text, as a Markdown page must be, so the site leaves it "
                    "out; save it as UTF-8"
                )
                continue
            published(written, source, destination / relative)
    finally:
        if reader is not None:
            reader.close()
    if coded:
        shown = ", ".join(coded[:3]) + (f" and {len(coded) - 3} more" if len(coded) > 3 else "")
        warnings.append(
            f"statements the site shows as code ({len(coded)}): {shown}; write a statement in English and TeX, and "
            "keep Lean names in the article's facts and implementation note"
        )
    # A note left out publishes nothing, whatever it sets; a README's setting is about its folder.
    named = [
        (_relative(source, blueprint).as_posix(), data)
        for source, data in snapshot.items()
        if _resolve(source) not in left_out or source.stem.casefold() == "readme"
    ]
    warnings.extend(unpublished_setting_issues(named))
    return _Publication(groups, targets, slots, warnings)


def _is_utf8(data: bytes) -> bool:
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        return False
    return True


def _read_page(text: str) -> tuple[str, tuple[str, ...], tuple[str, ...]]:
    """:func:`~autoform_cli.ui.publishable.publishable_article` of ``text``, or,
    for a page nested deeper than the site's converter can read, a finding
    that reads it as typed instead of stopping check or render."""

    try:
        return publishable_article(text)
    except RecursionError:
        finding = "the page nests lists deeper than the site's Markdown converter can read; flatten it"
        return published_page(text), (finding,), ()
