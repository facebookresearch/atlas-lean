"""Read-only formalization frontier derived from the Markdown runtime.

``work list`` uses the readiness rule behind the derived ``can_state`` and
``can_prove`` states, the runtime projection and the site's Next up card, so
they agree on what is ready. Its source targets are only paths in the
repository (:func:`is_repository_target`): it never carries a web address a
page's ``## Sources`` names, since the job list built from it is published. ``work context`` reports the runtime's
source targets, so it leaves out those the runtime contract omits. ``work nodes``
lists the pages still to break down: those whose derived state is
``not_ready``, as the site's search index marks them.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, replace
from pathlib import Path
from urllib.parse import urlsplit

from .runtime import RuntimeGraph, RuntimeNode, load_runtime_graph
from .status import is_definition


WORK_SCHEMA = "autoform-work/v2"
WORK_NODES_SCHEMA = "autoform-work-nodes/v1"
ASSUMPTIONS_SCHEMA = "autoform-assumptions/v1"


class WorkError(ValueError):
    pass


@dataclass(frozen=True, slots=True)
class WorkLeanTarget:
    declaration: str

    def as_dict(self) -> dict[str, str | None]:
        return {
            "declaration": self.declaration,
            # autoform-work/v2 keeps the key that the removed --lean-root
            # filled, so a consumer that reads it still parses.
            "source_file": None,
        }


@dataclass(frozen=True, slots=True)
class WorkItem:
    node_id: str
    article_id: str | None
    title: str
    article_path: str
    article_revision: str | None
    phase: str | None
    state: str
    claim_target: str
    blockers: tuple[str, ...]
    dependencies: tuple[str, ...]
    source_targets: tuple[str, ...]
    lean_targets: tuple[WorkLeanTarget, ...]
    assumes: tuple[str, ...] = ()
    open_statements: bool = False
    #: The article records ``statement: retracted``: a revision retracted its
    #: statement.
    revision: bool = False

    @property
    def ready(self) -> bool:
        return self.phase is not None

    def as_dict(self) -> dict[str, object]:
        return {
            "article_id": self.article_id,
            "article_path": self.article_path,
            "article_revision": self.article_revision,
            "assumes": list(self.assumes),
            "blockers": list(self.blockers),
            "claim_target": self.claim_target,
            "dependencies": list(self.dependencies),
            "lean_targets": [target.as_dict() for target in self.lean_targets],
            "node_id": self.node_id,
            "open_statements": self.open_statements,
            "phase": self.phase,
            "ready": self.ready,
            "revision": self.revision,
            "source_targets": list(self.source_targets),
            "state": self.state,
            "title": self.title,
        }


@dataclass(frozen=True, slots=True)
class WorkFrontier:
    source_revision: str
    items: tuple[WorkItem, ...]
    open_statements: bool = False

    def as_dict(self) -> dict[str, object]:
        return {
            "schema": WORK_SCHEMA,
            "open_statements": self.open_statements,
            "source_revision": self.source_revision,
            "items": [item.as_dict() for item in self.items],
        }

    def to_json(self) -> str:
        return json.dumps(self.as_dict(), sort_keys=True, separators=(",", ":"))


def _phase(node: RuntimeNode, blockers: tuple[str, ...]) -> str | None:
    if blockers or node.status.proved:
        return None
    return "proof" if node.status.stated else "statement"


def _blockers(node: RuntimeNode) -> tuple[str, ...]:
    # Report each reason where `list_ready_work` enforces it: finished articles
    # need no metadata, and an unfinished leaf needs it even when not ready.
    if not node.dispatchable:
        return ("roadmap:not-a-formalizable-leaf",)
    if node.status.proved:
        return ()
    metadata_blockers: list[str] = []
    if node.article_id is None:
        metadata_blockers.append("roadmap:missing-article-id")
    if node.source_sha256 is None or node.article_revision is None:
        metadata_blockers.append("roadmap:missing-article-revision")
    if metadata_blockers:
        return tuple(metadata_blockers)
    if node.assertions.not_ready:
        return ("roadmap:not-ready",)
    # Readiness comes from the derived status, which applies the project's
    # open-statement policy: strict projects wait for proof prerequisites to be
    # proved, open-statement projects only for prerequisites to be stated.
    return node.status.waiting_on


def _item(node: RuntimeNode, *, open_statements: bool) -> WorkItem:
    blockers = _blockers(node)
    return WorkItem(
        node_id=node.id,
        article_id=node.article_id,
        title=node.title,
        article_path=node.article_path,
        article_revision=node.article_revision,
        phase=_phase(node, blockers),
        state=node.status.state,
        claim_target=node.article_id or node.id,
        blockers=blockers,
        dependencies=node.dependencies,
        source_targets=node.source_targets,
        lean_targets=tuple(WorkLeanTarget(target.declaration) for target in node.lean_targets),
        assumes=node.status.assumes,
        open_statements=open_statements,
        revision=node.assertions.statement_retracted,
    )


def is_repository_target(target: str) -> bool:
    """Whether the work list keeps *target*, a source target: only a path in the repository, which ``urlsplit`` reads
    with no scheme and no host, and which reads as no web address either: it starts with neither ``//`` nor ``www.``
    and holds no ``://``. Anything else is dropped, ``mailto:`` and ``ftp://`` included."""
    try:
        split = urlsplit(target)
    except ValueError:
        return False
    return not (split.scheme or split.netloc or target.startswith("//") or target.casefold().startswith("www.")
                or "://" in target)


def _repository_targets_only(item: WorkItem) -> WorkItem:
    """*item* as the work list gives it: its source targets only the paths in the repository, in their order."""
    return replace(item, source_targets=tuple(filter(is_repository_target, item.source_targets)))


def list_ready_work(project_or_blueprint: str | Path) -> WorkFrontier:
    runtime = load_runtime_graph(project_or_blueprint)
    unfinished = [
        node
        for node in runtime.nodes
        if node.dispatchable and not node.mathlib and not node.status.proved
    ]
    missing = tuple(node.id for node in unfinished if node.article_id is None)
    if missing:
        raise WorkError(
            "formalizable leaves need durable article_id metadata: "
            + ", ".join(missing)
            + " (give each one with `autoform links set blueprint <ARTICLE>`)"
        )
    unversioned = tuple(node.id for node in unfinished if node.source_sha256 is None or node.article_revision is None)
    if unversioned:
        raise WorkError(
            "formalizable leaves need durable article revision metadata: "
            + ", ".join(unversioned)
        )
    items = tuple(
        _repository_targets_only(item)
        for node in runtime.nodes
        if (item := _item(node, open_statements=runtime.open_statements)).ready
    )
    return WorkFrontier(runtime.source_revision, items, open_statements=runtime.open_statements)


@dataclass(frozen=True, slots=True)
class NodeToExpand:
    """A page still to break down: its node, durable identity, title and article file."""

    node_id: str
    article_id: str | None
    title: str
    article_path: str

    def as_dict(self) -> dict[str, object]:
        return {
            "article_id": self.article_id,
            "article_path": self.article_path,
            "node_id": self.node_id,
            "title": self.title,
        }


@dataclass(frozen=True, slots=True)
class NodesToExpand:
    source_revision: str
    items: tuple[NodeToExpand, ...]

    def as_dict(self) -> dict[str, object]:
        return {
            "schema": WORK_NODES_SCHEMA,
            "source_revision": self.source_revision,
            "items": [item.as_dict() for item in self.items],
        }

    def to_json(self) -> str:
        return json.dumps(self.as_dict(), sort_keys=True, separators=(",", ":"))


def list_nodes_to_expand(project_or_blueprint: str | Path) -> NodesToExpand:
    """The pages still to break down, in node-id order: every page that is no
    container and whose derived state is ``not_ready`` (its annotation marks it
    not ready, and nothing states or proves it), the rows the site's search
    index gives kind ``node`` and status ``not_ready``. Reads the roadmap and
    its annotations only, so it needs no Lean build and no rendered site."""
    runtime = load_runtime_graph(project_or_blueprint)
    containers = {node.parent for node in runtime.nodes if node.parent is not None}
    items = tuple(
        sorted(
            (
                NodeToExpand(node.id, node.article_id, node.title, node.article_path)
                for node in runtime.nodes
                if node.id not in containers and node.status.state == "not_ready"
            ),
            key=lambda item: item.node_id,
        )
    )
    return NodesToExpand(runtime.source_revision, items)


def work_context(project_or_blueprint: str | Path, selector: str) -> tuple[str, WorkItem]:
    runtime = load_runtime_graph(project_or_blueprint)
    return runtime.source_revision, select_work_item(runtime, selector)


def select_work_item(runtime: RuntimeGraph, selector: str) -> WorkItem:
    """Select one article of a loaded runtime by node id or article_id."""
    matches = [
        node
        for node in runtime.nodes
        if node.id == selector or (node.article_id is not None and node.article_id == selector)
    ]
    if not matches:
        raise WorkError(
            f"no article matches {selector!r}; pass a path-derived node id such as"
            " chapter/article, without .md, or an article_id"
        )
    if len(matches) > 1:
        raise WorkError(
            f"{selector!r} matches more than one article: "
            + ", ".join(node.id for node in matches)
        )
    return _item(matches[0], open_statements=runtime.open_statements)


@dataclass(frozen=True, slots=True)
class AssumptionArticle:
    id: str
    article_id: str | None
    state: str
    declarations: tuple[str, ...]
    open: bool
    assumes: tuple[str, ...]
    allowed_open_declarations: tuple[str, ...]

    def as_dict(self) -> dict[str, object]:
        return {
            "allowed_open_declarations": list(self.allowed_open_declarations),
            "article_id": self.article_id,
            "assumes": list(self.assumes),
            "declarations": list(self.declarations),
            "id": self.id,
            "open": self.open,
            "state": self.state,
        }


@dataclass(frozen=True, slots=True)
class AssumptionContract:
    open_statements: bool
    source_revision: str
    articles: tuple[AssumptionArticle, ...]

    def as_dict(self) -> dict[str, object]:
        return {
            "schema": ASSUMPTIONS_SCHEMA,
            "open_statements": self.open_statements,
            "source_revision": self.source_revision,
            "articles": [article.as_dict() for article in self.articles],
        }

    def to_json(self) -> str:
        return json.dumps(self.as_dict(), sort_keys=True, separators=(",", ":"))


def assumption_contract(project_or_blueprint: str | Path) -> AssumptionContract:
    """Record which open statements each article's Lean code may reach.

    CI audits the Lean build against this: an open article's own declarations
    may keep a ``sorry`` proof, and every other article may reach only the open
    statements its Markdown dependencies declare. A theorem recording
    ``statement: retracted`` stays open while its ``lean:`` names the old
    declaration; a theorem that was never stated is not open, even with a
    ``lean:`` name, so CI rejects its ``sorry``. Mathlib articles are listed too,
    never open and allowed nothing, so CI can check that their names exist and
    reach no open statement. Under the strict policy no article is open and
    nothing is allowed. A module catalog is never open, so CI rejects a
    ``sorry`` in a declaration only it lists. Under the open policy, one that
    is not proved drops every name a non-catalog article's ``lean:`` also
    lists: that article owns the declaration, so its state decides whether the
    name is open.
    """
    runtime = load_runtime_graph(project_or_blueprint)
    declarations = {
        node.id: tuple(target.declaration for target in node.lean_targets)
        for node in runtime.nodes
    }
    owned = {name for node in runtime.nodes if node.catalog is None for name in declarations[node.id]}
    for node in runtime.nodes:
        if runtime.open_statements and node.catalog is not None and not node.status.proved:
            declarations[node.id] = tuple(name for name in declarations[node.id] if name not in owned)
    articles: list[AssumptionArticle] = []
    for node in sorted(runtime.nodes, key=lambda candidate: candidate.id):
        if not declarations[node.id]:
            continue
        is_open = (
            runtime.open_statements
            and node.catalog is None
            and not node.status.proved
            and not is_definition(node)
            and (node.status.stated or node.assertions.statement_retracted)
        )
        allowed = {name for assumed in node.status.assumes for name in declarations.get(assumed, ())}
        if is_open:
            allowed.update(declarations[node.id])
        articles.append(
            AssumptionArticle(
                id=node.id,
                article_id=node.article_id,
                state=node.status.state,
                declarations=declarations[node.id],
                open=is_open,
                assumes=node.status.assumes,
                allowed_open_declarations=tuple(sorted(allowed)),
            )
        )
    return AssumptionContract(runtime.open_statements, runtime.source_revision, tuple(articles))


__all__ = [
    "ASSUMPTIONS_SCHEMA",
    "WORK_SCHEMA",
    "AssumptionArticle",
    "AssumptionContract",
    "WorkError",
    "WorkFrontier",
    "WorkItem",
    "WorkLeanTarget",
    "assumption_contract",
    "list_ready_work",
    "select_work_item",
    "work_context",
]
