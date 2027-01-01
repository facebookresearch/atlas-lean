"""The graph's published data: the dependency catalog, ``dependencies/index.json``, and the whole-project map,
``dependencies/map/data/``, from one view of every article and dependency.

Each article keeps the address the book gave it, its route, and the catalog lists the articles in the book's reading
order. The map reads the catalog's records and typed relations, one level per file, with the old addresses of the move
ledger. Each row's ``data_url`` and ``url`` still name the explorer payloads the book published beside its pages.
"""

from __future__ import annotations

import json
from collections.abc import Callable, Collection, Iterable, Mapping, Sequence
from dataclasses import replace
from pathlib import Path
from urllib.parse import quote

from .. import moved as ledger_moves
from ..graph import Graph, Node, _containers
from ..markdown import relative_link
from ..status import NodeStatus
from . import project_map, site_index
from .graph_views import full_view, group_nodes

NodeLinks = Callable[[Path, Iterable[str]], Mapping[str, str]]

#: The project explorer's payload and the catalog, relative to the output's root.
PROJECT_PAYLOAD = "dependencies.json"
SEARCH_INDEX = "dependencies/index.json"


def is_card(node: Node, containers: Collection[str]) -> bool:
    """Whether the book shows *node* as a card on its container's page, as a
    statement or a module catalog that contains no article is shown; every
    other article is a page of its own."""
    return node.id not in containers and (node.formalizable or node.catalog is not None)


def is_result(node: Node, *, container: bool) -> bool:
    """Whether the book counts *node* as a result, as the catalog's ``result`` says: a concrete authored
    declaration, before it has Lean code too. Organization (a *container*), provenance and inventory are not."""
    return node.formalizable and node.catalog is None and not container and node.navigation != "source"


def _pages(
    graph: Graph, destination: Path, groups: Collection[str]
) -> tuple[Path, Path, dict[str, Path], dict[str, Path]]:
    """The project, full, chapter, and scope pages of the book's explorer for ``graph``, whose
    :func:`~autoform_cli.ui.graph_views.group_nodes` are ``groups``, under ``destination``."""

    # Each payload is written beside its page.
    project_page = (destination / PROJECT_PAYLOAD).with_suffix(".md")
    full_page = destination / "dependencies/full.md"
    chapter_pages = {group: destination / "dependencies/chapters" / f"{group or 'roadmap'}.md" for group in groups}
    parents = {node.parent for node in graph.nodes.values() if node.parent is not None}
    scope_pages = {
        node_id: (
            project_page
            if node_id == "roadmap"
            else chapter_pages[node_id]
            if node_id in chapter_pages
            else destination / "dependencies/scopes" / f"{node_id}.md"
        )
        for node_id in graph.nodes
        if node_id in parents
    }
    scope_pages["roadmap"] = project_page
    return project_page, full_page, chapter_pages, scope_pages


def _publication_contexts(
    graph: Graph,
    destination: Path,
    pages: tuple[Path, Path, Mapping[str, Path], Mapping[str, Path]],
) -> dict[str, tuple[Path, str]]:
    """Each article's reader context: the explorer payload its page read, and its scope."""
    project, full, chapters, scopes = pages
    known = {project, full, *chapters.values(), *scopes.values()}
    result: dict[str, tuple[Path, str]] = {}
    for node in graph.nodes.values():
        payload = scopes.get(node.id) or scope_page_path(destination, node.id, parent=node.parent)
        if payload not in known:
            payload = scopes.get(node.parent or "roadmap", project)
        scope = node.id if node.id in scopes else node.parent or "roadmap"
        result[node.id] = (payload.with_suffix(".json"), scope)
    return result


def write_graph_data(
    graph: Graph,
    statuses: dict[str, NodeStatus],
    destination: str | Path,
    *,
    node_links: NodeLinks,
    book_order: Sequence[str] = (),
    moves_root: Path | None = None,
    served: Callable[[str], bool] = lambda _folder: False,
    warnings_out: list[str] | None = None,
) -> tuple[Path, ...]:
    """Write the catalog and the map's files into *destination*, and return them.

    ``node_links`` resolves articles to their routes, their pages and anchors in the book, from a page.
    ``book_order`` lists node ids in the book's reading order; the catalog follows it, and the nodes it leaves out
    keep their dependency order after it. ``moves_root`` is the repository whose move ledger and receipt give the
    map's moved addresses (:func:`moved_addresses`), each folder whose page the book published counting as served
    (``served``, by the folder's node id); without it the map has none.
    """
    destination = Path(destination).resolve()
    pages = _pages(graph, destination, group_nodes(graph))
    scope_pages = pages[3]
    search_index = destination / SEARCH_INDEX
    containers = _containers(graph)

    complete = full_view(graph, statuses)
    if book_order:
        # The catalog, and so the map's search, reads the book's order, not the DAG's.
        rank = {node_id: index for index, node_id in enumerate(book_order)}
        complete = replace(complete, nodes=tuple(sorted(complete.nodes, key=lambda node: rank.get(node.id, len(rank)))))
    contexts = _publication_contexts(graph, destination, pages)
    context_links: dict[str, str] = {}
    metadata: dict[str, dict[str, object]] = {}
    # One bounded whole-catalog request, not one whole-graph request per article.
    routes = node_links(search_index, tuple(graph.nodes))
    for node in complete.nodes:
        payload, scope = contexts[node.id]
        original = graph.nodes[node.id]
        metadata[node.id] = {
            "result": is_result(original, container=node.id in containers),
            "scope": scope,
            "data_url": _search_index_link(payload, search_index),
            "parent": original.parent,
            "navigation": original.navigation,
            "area": original.area,
        }
        if node.id in routes:
            metadata[node.id]["route"] = routes[node.id]
        if node.id not in scope_pages:
            # The book's statement links the same page, so the catalog and the book agree.
            context_links[node.id] = _published_link(payload, search_index) + f"#node={quote(node.id, safe='')}"
            continue
        context_links[node.id] = _published_link(scope_pages[node.id], search_index)
    site_index.write_search_index(
        search_index, complete, context_links=context_links, metadata=metadata, warnings_out=warnings_out
    )
    # The whole-project map reads the same records and typed relations, one level per file.
    map_records, map_relations = project_map.records_from_view(complete, metadata)
    informal = [(node.id, target) for node in graph.nodes.values() for target in node.informal_dependencies]
    overwide: list[tuple[str, str, int]] = []
    map_files = project_map.build_project_map(
        map_records, map_relations, tracks_lean=graph.tracks_lean, informal=informal,
        old_addresses=moved_addresses(moves_root, search_index, served, warnings_out), overwide_out=overwide,
    )
    if warnings_out is not None:
        # A level the map can only show in pages is a level to classify: its own subfields would replace the pages.
        warnings_out.extend(
            f"map-overwide: {part_title} ({part}) has {count} parts directly below it, more than the "
            f"{project_map.GROUP_LIMIT} the map shows at once, so the map shows them in numbered groups"
            for part, part_title, count in overwide
        )
    return (search_index, *project_map.write_project_map(destination / project_map.MAP_DIRECTORY, map_files))


def moved_addresses(
    moves_root: Path | None, search_index: Path, served: Callable[[str], bool], warnings_out: list[str] | None,
) -> dict[str, dict[str, str]] | None:
    """Where the old addresses of ``moves_root``'s move ledger lead now, for the map's ``search.json`` (its ``moved``):
    the ledger, checked against its receipt and replayed over the catalog render just wrote, as the book's site hook
    replayed it (autoform_cli.moved.map_moved), a folder counting as served when ``served`` says the book published
    its page. None without a repository or a ledger. A ledger whose receipt or history cannot be read leaves the map
    no moved address, and ``warnings_out`` says why: the map never fails a render."""
    if moves_root is None:
        return None
    try:
        return ledger_moves.map_moved(Path(moves_root), json.loads(search_index.read_text(encoding="utf-8")), served)
    except Exception as error:  # noqa: BLE001 - said, not raised: the map then follows no old address
        reason = str(error) if isinstance(error, ledger_moves.CardDataError) else f"{type(error).__name__}: {error}"
        if warnings_out is not None:
            warnings_out.append(f"the project map keeps no moved address: {reason}")
        return None


def scope_page_path(destination: str | Path, node_id: str, *, parent: str | None = None) -> Path:
    """Return the smallest explorer scope of the book that contains a node.

    A node without a parent sits at the root, so the root chapter holds it.
    """
    destination = Path(destination).resolve()
    scope = parent if parent is not None else (node_id.rpartition("/")[0] or "roadmap")
    if scope == "roadmap":
        return destination / "dependencies/chapters/roadmap.md"
    if "/" not in scope:
        return destination / "dependencies/chapters" / f"{scope}.md"
    return destination / "dependencies/scopes" / f"{scope}.md"


def _published_link(target: Path, page: Path) -> str:
    # The book published README.md as index.html.
    if target.name == "README.md":
        target = target.with_name("index.md")
    return relative_link(target, page, ".html")


def _search_index_link(search_index: Path, page: Path) -> str:
    return relative_link(search_index, page, ".json")


__all__ = [
    "PROJECT_PAYLOAD",
    "SEARCH_INDEX",
    "is_card",
    "is_result",
    "moved_addresses",
    "scope_page_path",
    "write_graph_data",
]
