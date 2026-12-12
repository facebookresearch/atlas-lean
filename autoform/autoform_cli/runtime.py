"""Build a versioned, immutable runtime projection of a Markdown roadmap.

This module copies the validated canonical graph into a stable in-memory
contract for read-only consumers. The user-facing rules are the runtime
contract in ``autoform_cli/reference/runtime-and-publication.md``.

The schema ``autoform-runtime/v6`` is deeply immutable, and its declared
authority is ``markdown-articles``: the adapter copies hierarchy, typed
statement, proof and informal dependencies, authored assertions, derived
progress, and provenance, but provides no persistence or write API. A node's
informal dependencies keep a link ``check`` warns closes a cycle.
``RuntimeGraph.as_dict()`` and ``to_json()`` are deterministic compatibility
snapshots for consumers, not an authored or generated graph file.

Every article remains in the view so consumers can preserve the book's
arbitrary containment hierarchy. A node is dispatchable only when it is both a
formalizable article and a leaf; narrative containers and prose-only leaves are
never proof work units, and module inventories are non-formalizable,
non-dispatchable source records. The source revision hashes exact roadmap
article paths and bytes, and every file in ``blueprint/links/``, excluding
timestamps, absolute paths, Git state, and operational state.

Projection fails when an article's bytes no longer match the digest recorded
when the graph was loaded, so a source revision never labels node data parsed
from older bytes. A hand-built node without a digest makes no snapshot claim:
its ``source_sha256`` stays null and the revision covers whatever bytes its
article holds at projection time.
"""

from __future__ import annotations

import hashlib
import json
import stat
from dataclasses import dataclass
from pathlib import Path, PureWindowsPath
from urllib.parse import unquote, urlsplit

from ._fs import directory_path, path_is, resolved_path
from .graph import Graph, load_graph, roadmap_symlink_issues
from .lean import declaration_names
from .status import derive, is_definition

RUNTIME_SCHEMA = "autoform-runtime/v6"
RUNTIME_AUTHORITY = "markdown-articles"


class RuntimeProjectionError(ValueError):
    """The canonical graph could not be represented safely at runtime."""

    def __init__(self, issues: list[str] | tuple[str, ...]) -> None:
        self.issues = tuple(sorted(set(issues)))
        super().__init__("; ".join(self.issues))


@dataclass(frozen=True, slots=True)
class RuntimePaths:
    """Resolved local paths used while constructing a runtime projection."""

    project_root: Path
    blueprint_dir: Path


@dataclass(frozen=True, slots=True)
class RuntimeAssertions:
    """Authored facts copied from article frontmatter."""

    statement_formalized: bool
    statement_retracted: bool
    proof_formalized: bool
    not_ready: bool

    def as_dict(self) -> dict[str, bool]:
        return {
            "not_ready": self.not_ready,
            "proof_formalized": self.proof_formalized,
            "statement_formalized": self.statement_formalized,
            "statement_retracted": self.statement_retracted,
        }


@dataclass(frozen=True, slots=True)
class RuntimeStatus:
    """Progress recomputed from assertions and typed dependencies."""

    state: str
    can_state: bool
    can_prove: bool
    stated: bool
    proved: bool
    fully_proved: bool
    defined: bool
    assumes: tuple[str, ...]
    waiting_on: tuple[str, ...]

    def as_dict(self) -> dict[str, bool | str | list[str]]:
        return {
            "assumes": list(self.assumes),
            "can_prove": self.can_prove,
            "can_state": self.can_state,
            "defined": self.defined,
            "fully_proved": self.fully_proved,
            "proved": self.proved,
            "state": self.state,
            "stated": self.stated,
            "waiting_on": list(self.waiting_on),
        }


@dataclass(frozen=True, slots=True)
class RuntimeLeanTarget:
    """One authored Lean declaration."""

    declaration: str

    def as_dict(self) -> dict[str, str | None]:
        return {
            "declaration": self.declaration,
            # The v6 snapshot keeps the key that a local Lean scan filled, so a
            # consumer that reads it still parses.
            "source_file": None,
        }


@dataclass(frozen=True, slots=True)
class RuntimeNode:
    """One immutable article record exposed to runtime consumers."""

    id: str
    article_id: str | None
    source_sha256: str | None
    title: str
    article_path: str
    parent: str | None
    depth: int
    declaration: str | None
    formalizable: bool
    dispatchable: bool
    statement_dependencies: tuple[str, ...]
    proof_dependencies: tuple[str, ...]
    dependencies: tuple[str, ...]
    assertions: RuntimeAssertions
    status: RuntimeStatus
    origin: str | None
    source_targets: tuple[str, ...]
    lean_targets: tuple[RuntimeLeanTarget, ...]
    mathlib: bool
    mathlib_declarations: tuple[str, ...]
    mathlib_file: str | None
    catalog: str | None = None
    informal_dependencies: tuple[str, ...] = ()
    article_revision: str | None = None

    def as_dict(self) -> dict[str, object]:
        return {
            "article_id": self.article_id,
            "article_path": self.article_path,
            "article_revision": self.article_revision,
            "assertions": self.assertions.as_dict(),
            "catalog": self.catalog,
            "declaration": self.declaration,
            "dependencies": list(self.dependencies),
            "depth": self.depth,
            "dispatchable": self.dispatchable,
            "formalizable": self.formalizable,
            "id": self.id,
            "informal_dependencies": list(self.informal_dependencies),
            "lean_targets": [target.as_dict() for target in self.lean_targets],
            "mathlib": self.mathlib,
            "mathlib_declarations": list(self.mathlib_declarations),
            "mathlib_file": self.mathlib_file,
            "origin": self.origin,
            "parent": self.parent,
            "proof_dependencies": list(self.proof_dependencies),
            "source_targets": list(self.source_targets),
            "source_sha256": self.source_sha256,
            "statement_dependencies": list(self.statement_dependencies),
            "status": self.status.as_dict(),
            "title": self.title,
        }


@dataclass(frozen=True, slots=True)
class RuntimeGraph:
    """The complete versioned runtime view of an authored roadmap."""

    schema: str
    authority: str
    source_revision: str
    blueprint_path: str
    nodes: tuple[RuntimeNode, ...]
    article_count: int
    formalizable_count: int
    dispatchable_count: int
    dependency_count: int
    maximum_depth: int
    open_statements: bool = False

    def get(self, node_id: str) -> RuntimeNode | None:
        """Return a node without exposing mutable lookup state."""

        return next((node for node in self.nodes if node.id == node_id), None)

    def as_dict(self) -> dict[str, object]:
        """Return a canonical JSON-compatible compatibility snapshot."""

        return {
            "article_count": self.article_count,
            "authority": self.authority,
            "blueprint_path": self.blueprint_path,
            "dependency_count": self.dependency_count,
            "dispatchable_count": self.dispatchable_count,
            "formalizable_count": self.formalizable_count,
            "maximum_depth": self.maximum_depth,
            "nodes": [node.as_dict() for node in self.nodes],
            "open_statements": self.open_statements,
            "schema": self.schema,
            "source_revision": self.source_revision,
        }

    def to_json(self) -> str:
        """Serialize the compatibility snapshot deterministically."""

        return json.dumps(self.as_dict(), sort_keys=True, separators=(",", ":"))


# The folders a project root may keep its blueprint in: ``blueprint/``, and
# ``graph/``, the name ATLAS moves its blueprint to. A project has one of them.
PROJECT_BLUEPRINT_FOLDERS = ("blueprint", "graph")


def project_blueprint_folders(candidate: Path) -> list[str]:
    """The folders of PROJECT_BLUEPRINT_FOLDERS that hold a roadmap under *candidate*."""

    return [name for name in PROJECT_BLUEPRINT_FOLDERS if path_is(candidate / name / "roadmap", stat.S_ISDIR)]


def resolve_runtime_paths(project_or_blueprint: str | Path) -> RuntimePaths:
    """Resolve an Autoform project root or its blueprint directory.

    A project root keeps its blueprint in ``blueprint/`` or ``graph/``
    (PROJECT_BLUEPRINT_FOLDERS); one with a roadmap in both is rejected, as is
    a directory that simultaneously looks like a project and a blueprint,
    rather than choosing an interpretation that could change project-relative
    paths.
    """

    supplied = Path(project_or_blueprint).expanduser()
    if path_is(supplied, stat.S_ISLNK, follow_symlinks=False):
        raise RuntimeProjectionError(["project or blueprint path is a symbolic link"])
    candidate = directory_path(supplied)
    if candidate is None or not path_is(candidate, stat.S_ISDIR):
        raise RuntimeProjectionError(["project or blueprint directory does not exist"])

    is_blueprint = path_is(candidate / "roadmap", stat.S_ISDIR)
    folders = project_blueprint_folders(candidate)
    if len(folders) > 1:
        raise RuntimeProjectionError(["project has a roadmap in both blueprint/ and graph/"])
    if is_blueprint and folders:
        raise RuntimeProjectionError(["input is ambiguous between a project and blueprint directory"])
    if folders:
        project_root = candidate
        blueprint_dir = directory_path(candidate / folders[0])
        if blueprint_dir is None:
            raise RuntimeProjectionError(["blueprint directory cannot be resolved"])
    elif is_blueprint:
        blueprint_dir = candidate
        project_root = candidate.parent.resolve()
    else:
        raise RuntimeProjectionError(["roadmap directory does not exist"])

    try:
        blueprint_dir.relative_to(project_root)
    except ValueError as error:
        raise RuntimeProjectionError(["blueprint directory escapes the project root"]) from error
    _reject_roadmap_symlinks(blueprint_dir)
    return RuntimePaths(project_root=project_root, blueprint_dir=blueprint_dir)


def load_runtime_graph(project_or_blueprint: str | Path) -> RuntimeGraph:
    """Load the canonical graph once and return its immutable runtime view."""

    paths = resolve_runtime_paths(project_or_blueprint)
    graph = load_graph(paths.blueprint_dir)
    return build_runtime_graph(graph, project_root=paths.project_root)


def build_runtime_graph(graph: Graph, *, project_root: str | Path) -> RuntimeGraph:
    """Copy an already validated canonical graph into the runtime contract.

    Raises ``RuntimeProjectionError``, with a retry hint, when an article's
    bytes no longer match the digest ``load_graph`` recorded. A hand-built
    node without a digest is not checked; the source revision covers whatever
    bytes its article holds when projected.
    """

    project = Path(project_root).expanduser().resolve()
    blueprint = graph.blueprint_dir.resolve()
    issues: list[str] = []
    try:
        blueprint_path = blueprint.relative_to(project).as_posix()
    except ValueError:
        raise RuntimeProjectionError(["blueprint directory escapes the project root"]) from None

    _reject_roadmap_symlinks(blueprint)
    node_ids = set(graph.nodes)
    article_paths: dict[str, str] = {}
    seen_article_paths: set[str] = set()
    revision_paths: dict[str, str] = {}
    article_bytes: dict[str, bytes] = {}

    for key in sorted(graph.nodes):
        node = graph.nodes[key]
        if key != node.id:
            issues.append(f"node key does not match node id: {key}")
        if node.parent is not None and node.parent not in node_ids:
            issues.append(f"{node.id}: parent does not name a runtime node")
        expected_dependencies = _ordered_union(node.statement_dependencies, node.proof_dependencies)
        if node.dependencies != expected_dependencies:
            issues.append(f"{node.id}: dependency union does not match typed dependencies")
        for dependency in (
            *node.statement_dependencies,
            *node.proof_dependencies,
            *node.dependencies,
            *node.informal_dependencies,
        ):
            if dependency not in node_ids:
                issues.append(f"{node.id}: dependency does not name a runtime node: {dependency}")

        try:
            relative_blueprint = node.path.resolve().relative_to(blueprint)
            relative_project = node.path.resolve().relative_to(project)
        except ValueError:
            issues.append(f"{node.id}: article path escapes the project or blueprint")
            continue
        if not relative_blueprint.parts or relative_blueprint.parts[0] != "roadmap":
            issues.append(f"{node.id}: article is not under the canonical roadmap directory")
            continue
        if _node_id(relative_blueprint) != node.id:
            issues.append(f"{node.id}: article path does not match its path-derived id")
        if node.path.is_symlink():
            issues.append(f"{node.id}: article path is a symbolic link")
        try:
            content = node.path.read_bytes()
        except OSError:
            issues.append(f"{node.id}: article cannot be read")
            continue
        # The source revision hashes these bytes, so they must be the bytes the
        # node was parsed from. A hand-built node without a digest makes no
        # snapshot claim, and the revision covers whatever bytes are read here.
        if node.source_sha256 is not None and hashlib.sha256(content).hexdigest() != node.source_sha256:
            issues.append(
                f"{node.id}: the article changed after the graph was loaded; "
                "load the graph again, or retry after the project is idle"
            )
        article_path = relative_project.as_posix()
        if article_path in seen_article_paths:
            issues.append(f"{node.id}: article path is duplicated")
        seen_article_paths.add(article_path)
        article_paths[node.id] = article_path
        revision_paths[node.id] = relative_blueprint.as_posix()
        article_bytes[node.id] = content

    _validate_depths(graph, issues)
    if issues:
        raise RuntimeProjectionError(issues)

    statuses = derive(graph)

    parents = {node.parent for node in graph.nodes.values() if node.parent is not None}
    runtime_nodes: list[RuntimeNode] = []
    for node_id in sorted(graph.nodes):
        node = graph.nodes[node_id]
        node_status = statuses[node_id]
        runtime_nodes.append(
            RuntimeNode(
                id=node.id,
                article_id=node.article_id,
                source_sha256=node.source_sha256,
                article_revision=node.article_revision,
                title=node.title,
                article_path=article_paths[node.id],
                parent=node.parent,
                depth=node.depth,
                declaration=node.declaration,
                catalog=node.catalog,
                formalizable=node.formalizable,
                dispatchable=(
                    node.catalog is None and node.formalizable and node_id not in parents
                ),
                statement_dependencies=node.statement_dependencies,
                proof_dependencies=node.proof_dependencies,
                dependencies=node.dependencies,
                informal_dependencies=node.informal_dependencies,
                assertions=RuntimeAssertions(
                    statement_formalized=node.statement_formalized,
                    statement_retracted=node.statement_retracted,
                    proof_formalized=node.proof_formalized,
                    not_ready=node.not_ready,
                ),
                status=RuntimeStatus(
                    state=node_status.key,
                    can_state=node_status.can_state,
                    can_prove=node_status.can_prove,
                    stated=node_status.stated,
                    proved=node_status.proved,
                    fully_proved=node_status.fully_proved,
                    defined=is_definition(node) and node_status.stated,
                    assumes=node_status.assumes,
                    waiting_on=node_status.waiting_on,
                ),
                origin=node.origin,
                # Leave out a value the projection cannot represent instead of
                # refusing the whole project.
                source_targets=tuple(
                    target for target in node.sources if _source_target_is_confined(node.path, target, blueprint)
                ),
                lean_targets=tuple(RuntimeLeanTarget(name) for name in declaration_names(node.lean or "")),
                mathlib=node.mathlib,
                mathlib_declarations=tuple(declaration_names(node.mathlib_declaration or "")),
                mathlib_file=_portable_mathlib_file(node.mathlib_file),
            )
        )

    nodes = tuple(runtime_nodes)
    runtime = RuntimeGraph(
        schema=RUNTIME_SCHEMA,
        authority=RUNTIME_AUTHORITY,
        source_revision=_source_revision(revision_paths, article_bytes, graph.links_sha256),
        blueprint_path=blueprint_path,
        nodes=nodes,
        article_count=len(nodes),
        formalizable_count=sum(node.formalizable for node in nodes),
        dispatchable_count=sum(node.dispatchable for node in nodes),
        dependency_count=sum(len(node.dependencies) for node in nodes),
        maximum_depth=max((node.depth for node in nodes), default=0),
        open_statements=graph.open_statements,
    )
    _validate_runtime(runtime)
    return runtime


def _reject_roadmap_symlinks(blueprint: Path) -> None:
    roadmap = blueprint / "roadmap"
    if not path_is(roadmap, stat.S_ISDIR):
        raise RuntimeProjectionError(["roadmap directory does not exist"])
    symlink_issues = roadmap_symlink_issues(blueprint)
    if symlink_issues:
        raise RuntimeProjectionError(symlink_issues)


def _ordered_union(first: tuple[str, ...], second: tuple[str, ...]) -> tuple[str, ...]:
    values = list(first)
    seen = set(values)
    for value in second:
        if value not in seen:
            values.append(value)
            seen.add(value)
    return tuple(values)


def _node_id(relative_blueprint: Path) -> str:
    relative = relative_blueprint.relative_to("roadmap")
    if relative.name.casefold() == "readme.md":
        parent = relative.parent.as_posix()
        return parent if parent != "." else "roadmap"
    return relative.with_suffix("").as_posix()


def _source_target_is_confined(article: Path, target: str, blueprint: Path) -> bool:
    try:
        split = urlsplit(target)
    except ValueError:  # an unbalanced IPv6 bracket, for one
        return False
    if split.scheme.casefold() in {"http", "https"}:
        return True
    if split.scheme or split.netloc:
        return False
    value = unquote(split.path)
    if not value:
        return True
    path = Path(value)
    windows = PureWindowsPath(value)
    if path.is_absolute() or windows.is_absolute():
        return False
    resolved = resolved_path(article.parent / path)
    return resolved is not None and resolved.is_relative_to(blueprint)


def _portable_mathlib_file(value: str | None) -> str | None:
    # A Windows anchor covers POSIX absolute paths too, and also the
    # drive-relative C:x and rooted \x, which are not absolute but do not name
    # a path inside the project either.
    windows = PureWindowsPath(value or "")
    if not value or windows.anchor or ".." in windows.parts:
        return None
    return value.replace("\\", "/")


def projection_omissions(graph: Graph) -> list[str]:
    """Name each value work and search leave out of the projection, for check to warn about."""
    blueprint = graph.blueprint_dir.resolve()
    omissions = []
    for node in graph.nodes.values():
        for target in node.sources:
            if not _source_target_is_confined(node.path, target, blueprint):
                omissions.append(
                    f"{node.id}: work and search omit this source target, which is neither an http(s) link "
                    f"nor a path inside the blueprint: {target!r}"
                )
        if node.mathlib_file and _portable_mathlib_file(node.mathlib_file) is None:
            omissions.append(
                f"{node.id}: search reports mathlib_file as null, since it is not a portable relative path: "
                f"{node.mathlib_file!r}"
            )
    return omissions


def _validate_depths(graph: Graph, issues: list[str]) -> None:
    resolved: dict[str, int] = {}
    for node_id in sorted(graph.nodes):
        node = graph.nodes[node_id]
        if node_id not in resolved:
            trail: list[str] = []
            seen: set[str] = set()
            current = node_id
            valid = True
            while current not in resolved:
                if current in seen or current not in graph.nodes:
                    valid = False
                    break
                seen.add(current)
                trail.append(current)
                parent = graph.nodes[current].parent
                if parent is None:
                    depth = -1
                    break
                current = parent
            else:
                depth = resolved[current]

            if valid:
                for candidate in reversed(trail):
                    depth += 1
                    resolved[candidate] = depth

        if node_id in resolved:
            depth = resolved[node_id]
        else:
            seen = set()
            parent = node.parent
            depth = 0
            while parent is not None:
                if parent in seen or parent not in graph.nodes:
                    break
                seen.add(parent)
                depth += 1
                parent = graph.nodes[parent].parent
        if node.depth != depth:
            issues.append(f"{node.id}: depth does not match the parent chain")


def _source_revision(
    article_paths: dict[str, str], article_bytes: dict[str, bytes], links_sha256: str | None
) -> str:
    digest = hashlib.sha256(b"autoform-runtime-source/v1\0")
    for node_id in sorted(article_paths):
        path = article_paths[node_id].encode("utf-8")
        content = article_bytes[node_id]
        digest.update(len(path).to_bytes(8, "big"))
        digest.update(path)
        digest.update(len(content).to_bytes(8, "big"))
        digest.update(content)
    # As loaded, like the node data; a vault without annotations keeps its revision.
    if links_sha256 is not None:
        digest.update(b"links\0" + links_sha256.encode("ascii"))
    return digest.hexdigest()


def _validate_runtime(runtime: RuntimeGraph) -> None:
    issues: list[str] = []
    nodes = {node.id: node for node in runtime.nodes}
    parents_with_children = {
        node.parent for node in runtime.nodes if node.parent is not None
    }
    if len(nodes) != len(runtime.nodes):
        issues.append("runtime node ids are not unique")
    for node in runtime.nodes:
        if node.parent is not None and node.parent not in nodes:
            issues.append(f"{node.id}: runtime parent does not resolve")
        if node.dependencies != _ordered_union(node.statement_dependencies, node.proof_dependencies):
            issues.append(f"{node.id}: runtime dependency union is inconsistent")
        if any(dependency not in nodes for dependency in (*node.dependencies, *node.informal_dependencies)):
            issues.append(f"{node.id}: runtime dependency does not resolve")
        has_children = node.id in parents_with_children
        if node.dispatchable and (not node.formalizable or has_children):
            issues.append(f"{node.id}: dispatchable node is not a formalizable leaf")
        if node.catalog is not None and node.dispatchable:
            issues.append(f"{node.id}: catalog node is dispatchable")
        if node.catalog not in {None, "module"}:
            issues.append(f"{node.id}: runtime catalog kind is unsupported")
        if Path(node.article_path).is_absolute() or PureWindowsPath(node.article_path).is_absolute():
            issues.append(f"{node.id}: runtime article path is absolute")
    if runtime.article_count != len(runtime.nodes):
        issues.append("runtime article count is inconsistent")
    if runtime.formalizable_count != sum(node.formalizable for node in runtime.nodes):
        issues.append("runtime formalizable count is inconsistent")
    if runtime.dispatchable_count != sum(node.dispatchable for node in runtime.nodes):
        issues.append("runtime dispatchable count is inconsistent")
    if runtime.dependency_count != sum(len(node.dependencies) for node in runtime.nodes):
        issues.append("runtime dependency count is inconsistent")
    if runtime.maximum_depth != max((node.depth for node in runtime.nodes), default=0):
        issues.append("runtime maximum depth is inconsistent")
    if issues:
        raise RuntimeProjectionError(issues)


__all__ = [
    "RUNTIME_AUTHORITY",
    "RUNTIME_SCHEMA",
    "RuntimeAssertions",
    "RuntimeGraph",
    "RuntimeLeanTarget",
    "RuntimeNode",
    "RuntimePaths",
    "RuntimeProjectionError",
    "RuntimeStatus",
    "build_runtime_graph",
    "load_runtime_graph",
    "projection_omissions",
    "resolve_runtime_paths",
]
