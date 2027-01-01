"""The theorem DAG as the published data reads it: every article and dependency, containers rolled up.

The Markdown graph remains the source of truth. :func:`full_view` presents every node, a container as a scope that
summarizes the formalization targets beneath it, and every typed dependency, for the dependency catalog and the map,
without inventing a second graph format. Navigation roles never change identity, containment, readiness, or edges.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from typing import Iterable, Literal

from ..graph import Graph, Node
from ..status import INVENTORY_STATES, STATES, NodeStatus, State, topological_order


ViewKind = Literal["project", "chapter", "full"]
NodeKind = Literal["scope", "boundary", "node"]

INVENTORY_STATUSES = tuple(state.key for state in INVENTORY_STATES)


@dataclass(frozen=True, slots=True)
class ViewNode:
    """A node as presented in one graph projection."""

    id: str
    title: str
    kind: NodeKind
    members: tuple[str, ...]
    status_counts: tuple[tuple[str, int], ...]
    declaration: str | None = None
    status_key: str | None = None
    #: Whether a node is fully proved, or for a scope whether it has targets and every one of them is.
    complete: bool = False
    catalog: str | None = None
    summary: str | None = None
    lean: str | None = None
    area: str | None = None
    navigation: str | None = None
    #: A scope's statements as the book's "Fully proved" figure counts them, and how many of them are fully proved;
    #: None for any other node.
    statement_count: int | None = None
    fully_proved_count: int | None = None

    @property
    def item_count(self) -> int:
        return sum(count for _, count in self.status_counts)


@dataclass(frozen=True, slots=True)
class ViewEdge:
    """One projected relation, retaining statement/proof edge semantics."""

    source: str
    target: str
    statement_count: int = 0
    proof_count: int = 0

    @property
    def dependency_count(self) -> int:
        return self.statement_count + self.proof_count


@dataclass(frozen=True, slots=True)
class GraphView:
    """A deterministic, renderer-neutral projection of a blueprint graph."""

    kind: ViewKind
    title: str
    nodes: tuple[ViewNode, ...]
    edges: tuple[ViewEdge, ...]
    scope: str | None = None
    summary: str | None = None
    overview: bool = False

    @property
    def member_ids(self) -> tuple[str, ...]:
        return tuple(dict.fromkeys(member for node in self.nodes for member in node.members))


def group_id(node_id: str) -> str:
    """Return the publication chapter containing *node_id*.

    The renderer publishes the first roadmap path segment as one textbook
    chapter.  Nodes directly under ``roadmap/`` share its root chapter.
    """
    head, separator, _ = node_id.partition("/")
    return head if separator else ""


def group_nodes(graph: Graph) -> dict[str, tuple[str, ...]]:
    """Group articles under their top-level roadmap container."""
    return _group_nodes(graph, _containment_children(graph))


def _group_nodes(graph: Graph, children: dict[str, tuple[str, ...]]) -> dict[str, tuple[str, ...]]:
    grouped: dict[str, list[str]] = {}
    for node_id in topological_order(graph):
        if node_id == "roadmap":
            continue
        if node_id in children:
            continue
        scope = _top_scope(graph, node_id, children)
        grouped.setdefault(scope, [])
        grouped[scope].append(node_id)
    return {group: tuple(node_ids) for group, node_ids in grouped.items()}


def full_view(graph: Graph, statuses: dict[str, NodeStatus]) -> GraphView:
    """Present every article and dependency, with container status rolled up."""
    view = _node_view(graph, statuses, graph.nodes, containers=container_nodes(graph, statuses))
    return GraphView(
        kind="full",
        title="Full dependency graph",
        nodes=view.nodes,
        edges=view.edges,
        summary=graph.nodes["roadmap"].summary if "roadmap" in graph.nodes else None,
    )


def _node_view(
    graph: Graph,
    statuses: dict[str, NodeStatus],
    selected: Iterable[str],
    *,
    containers: dict[str, ViewNode],
) -> GraphView:
    order_index = {node_id: index for index, node_id in enumerate(topological_order(graph))}
    ordered_ids = sorted(selected, key=order_index.__getitem__)
    selected_ids = frozenset(ordered_ids)
    # A container is a chapter or section page, not a result: drawing it as a
    # theorem gave it the "ready to state" status of an empty statement.
    nodes = tuple(
        containers[node_id] if node_id in containers else _theorem_node(graph.nodes[node_id], statuses[node_id])
        for node_id in ordered_ids
    )
    edge_counts: dict[tuple[str, str], list[int]] = defaultdict(lambda: [0, 0])
    for target in ordered_ids:
        node = graph.nodes[target]
        statement = set(node.statement_dependencies)
        for source in node.statement_dependencies:
            if source in selected_ids:
                edge_counts[(source, target)][0] += 1
        for source in node.proof_dependencies:
            if source in selected_ids and source not in statement:
                edge_counts[(source, target)][1] += 1
    return GraphView(kind="full", title="", nodes=nodes, edges=_edges(edge_counts))


def _edges(counts: dict[tuple[str, str], list[int]]) -> tuple[ViewEdge, ...]:
    return tuple(
        ViewEdge(source, target, statement_count=values[0], proof_count=values[1])
        for (source, target), values in sorted(counts.items())
    )


def _theorem_node(node: Node, node_status: NodeStatus) -> ViewNode:
    return ViewNode(
        id=node.id,
        title=node.title,
        kind="node",
        members=(node.id,),
        status_counts=((display_state(node, node_status).key, 1),),
        declaration=node.declaration,
        catalog=node.catalog,
        status_key=display_status_key(node, node_status),
        complete=node_status.fully_proved,
        summary=node.summary,
        lean=node.lean,
        area=node.area,
    )


def is_scope_target(node: Node) -> bool:
    """Whether a scope counts *node* as formalization work.

    Only leaves that declare something or are marked not ready count, so a
    note cannot hold a finished chapter open but deferred work does. A module
    catalog is inventory evidence, never a target. The book's progress
    figures and ``autoform check`` count with _is_countable instead, which
    leaves out a not-ready leaf that declares nothing; this predicate counts
    one, as audit's scope completion does inline (README, "What coverage
    completeness does and does not claim").
    """
    return node.catalog is None and (node.formalizable or node.not_ready)


def _inventory_state(node: Node, node_status: NodeStatus) -> State | None:
    """Return a module catalog's neutral inventory state, or None for any other node.

    A catalog is checked once it is fully proved and pending until then. Every
    view names a catalog by this state rather than by its derived one, which
    would present an inventory as mathematical work.
    """
    if node.catalog != "module":
        return None
    checked, pending = INVENTORY_STATES
    return checked if node_status.fully_proved else pending


def display_status_key(node: Node, node_status: NodeStatus) -> str:
    """Return the state a node is coloured in: its own, or planned for a catalog.

    An inventory is deliberately neutral, checked or not: it records source
    accounting, not progress on a mathematical target.
    """
    return "planned" if _inventory_state(node, node_status) else node_status.key


def display_state(node: Node, node_status: NodeStatus) -> State:
    """Return the state a node is named by: a catalog's inventory state, otherwise its own."""
    return _inventory_state(node, node_status) or node_status.state


def _scope_node(
    graph: Graph,
    statuses: dict[str, NodeStatus],
    view_id: str,
    title: str,
    leaves: Iterable[str],
    *,
    members: tuple[str, ...] | None = None,
    summary: str | None = None,
    area: str | None = None,
    navigation: str | None = None,
) -> ViewNode:
    """Summarize a container by the formalization targets beneath it.

    The targets are the scope's members. Its status counts, and so its items,
    are those targets by state plus every catalog beneath it, which counts
    apart as a module inventory. In a node-level view the box stands for
    the container itself, so *members* is the container, while its counts
    still describe what lies beneath it.

    Its status is its least complete target's, so it also counts its
    statements as the book's "Fully proved" figure counts them, every leaf
    that declares something (_is_countable), and how many of those are fully
    proved: a not-ready leaf that declares nothing holds the status open but
    is not a statement there.
    """
    leaves = tuple(leaves)
    targets = tuple(node_id for node_id in leaves if is_scope_target(graph.nodes[node_id]))
    statements = tuple(node_id for node_id in leaves if graph.nodes[node_id].formalizable)
    counts = _status_counts(graph, leaves, statuses)
    return ViewNode(
        id=view_id,
        title=title,
        kind="scope",
        members=targets if members is None else members,
        status_counts=counts,
        status_key=_rollup_status_key(counts),
        complete=bool(targets) and all(statuses[node_id].fully_proved for node_id in targets),
        summary=summary,
        area=area,
        navigation=navigation,
        statement_count=len(statements),
        fully_proved_count=sum(statuses[node_id].fully_proved for node_id in statements),
    )


def container_nodes(graph: Graph, statuses: dict[str, NodeStatus]) -> dict[str, ViewNode]:
    """Every container as it appears in a node-level view."""
    children = _containment_children(graph)
    return {
        node_id: _scope_node(
            graph,
            statuses,
            node_id,
            graph.nodes[node_id].title,
            _leaf_descendants(children, node_id),
            members=(node_id,),
            summary=graph.nodes[node_id].summary,
            area=graph.nodes[node_id].area,
            navigation=graph.nodes[node_id].navigation,
        )
        for node_id in children
        if node_id in graph.nodes
    }


def _status_counts(
    graph: Graph,
    node_ids: Iterable[str],
    statuses: dict[str, NodeStatus],
) -> tuple[tuple[str, int], ...]:
    """Count scope targets by state, and module inventories apart.

    Only a scope target colours a ring by state, so a prose or note leaf
    colours none. A catalog counts as a checked or pending inventory, never
    under its target state.
    """
    counts = {state.key: 0 for state in STATES}
    inventories = dict.fromkeys(INVENTORY_STATUSES, 0)
    for node_id in node_ids:
        node = graph.nodes[node_id]
        node_status = statuses[node_id]
        inventory = _inventory_state(node, node_status)
        if inventory is not None:
            inventories[inventory.key] += 1
        elif is_scope_target(node):
            counts[node_status.key] += 1
    state_counts = tuple(
        (state.key, counts[state.key]) for state in STATES if counts[state.key]
    )
    return (*state_counts, *((key, count) for key, count in inventories.items() if count))


def _rollup_status_key(counts: tuple[tuple[str, int], ...]) -> str:
    """Use the least-complete descendant, by a scope's *counts*, as a container's honest status."""
    target_counts = tuple(
        (key, count) for key, count in counts if key not in INVENTORY_STATUSES
    )
    return target_counts[-1][0] if target_counts else "planned"


def _top_scope(graph: Graph, node_id: str, children: dict[str, tuple[str, ...]]) -> str:
    """Return the canonical roadmap scope containing *node_id*."""
    current = node_id
    while graph.nodes[current].parent is not None:
        parent = graph.nodes[current].parent
        if parent == "roadmap":
            return current if current in children else "roadmap"
        current = parent
    # Hand-built/legacy in-memory graphs did not carry containment. Preserve
    # their path-based chapter grouping without weakening Markdown inference.
    return group_id(node_id) or "roadmap"


def _leaf_descendants(children: dict[str, tuple[str, ...]], node_id: str) -> tuple[str, ...]:
    leaves: list[str] = []
    pending = [node_id]
    while pending:
        current = pending.pop()
        contained = children.get(current)
        if contained:
            pending.extend(reversed(contained))
        else:
            leaves.append(current)
    return tuple(leaves)


def _containment_children(graph: Graph) -> dict[str, tuple[str, ...]]:
    """Index direct containment once per view, rejecting hand-built cycles.

    ``load_graph`` only produces forests; checking here keeps every parent walk
    in a view finite for graphs built in memory.
    """
    children: dict[str, list[str]] = {}
    for node in graph.nodes.values():
        if node.parent is not None:
            children.setdefault(node.parent, []).append(node.id)
    acyclic: set[str] = set()
    for node_id in graph.nodes:
        trail: set[str] = set()
        current: str | None = node_id
        while current is not None and current in graph.nodes and current not in acyclic:
            if current in trail:
                raise ValueError("article containment is not a forest")
            trail.add(current)
            current = graph.nodes[current].parent
        acyclic |= trail
    return {parent: tuple(node_ids) for parent, node_ids in children.items()}


__all__ = [
    "GraphView",
    "ViewEdge",
    "ViewNode",
    "container_nodes",
    "display_state",
    "display_status_key",
    "full_view",
    "group_id",
    "group_nodes",
    "is_scope_target",
]
