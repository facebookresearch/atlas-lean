"""Compile an Autoform dependency graph from its Markdown blueprint.

Markdown is the human wiki and, with the annotations in ``blueprint/links/``
(:mod:`.annotations`), the sole authored graph representation: node paths are
stable ids, an annotation carries checked facts, and links under
the two dependency headings are typed edges. ``Graph`` is only a validated
in-memory projection. It rejects broken links and cycles instead of persisting
a second graph file that could drift from the book.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
import sys
from collections import deque
from collections.abc import Collection, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from html import unescape
from pathlib import Path
from urllib.parse import unquote, urlsplit

from ._fs import is_within as _is_within
from ._fs import path_is
from .annotations import DECLARATION_KEYS as _CATALOG_DECLARATION_KEYS
from .annotations import REJECTED, Drops, article_revision, read_links
from .annotations import SETTINGS as _SETTINGS
from .lean import declaration_names
from .markdown import (
    _CODE_SPAN,
    _INLINE_MATH,
    PAGE_SUFFIXES,
    _blank_code,
    _block_links,
    _definition_span,
    _is_hidden_path,
    _line_links,
    _written_column,
    content_lines,
    directory_path,
    first_unclosed_fence,
    frontmatter_end,
    link_definitions,
    markdown_links,
    mask_code_and_comments,
    resolved_path,
    text_blocks,
)
from .markdown import HEADING as _HEADING


#: A display formula written inside a paragraph, ``$$...$$``. There the site reads ``\[...\]`` as escaped
#: brackets, such as a citation, not as a formula.
_DISPLAY_MATH = re.compile(r"(?<!\\)\$\$(.+?)(?<!\\)\$\$", re.DOTALL)
#: An inline link or image; its label may hold bracket pairs, as the page reads it.
_MARKDOWN_LINK_TEXT = re.compile(r"!?\[((?:[^\[\]]|\[[^\[\]]*\])+)\]\([^)]*\)")
#: A full, collapsed or shortcut reference link: ``[text][label]``, ``[label][]`` or ``[label]``.
_REFERENCE_LINK_TEXT = re.compile(r"!?\[((?:[^\[\]]|\[[^\[\]]*\])+)\](?:\[([^\[\]]*)\])?")
_HTML_TAG = re.compile(r"<[A-Za-z/!][^>]*>")
#: A heading with no space after its ``#`` marks, ``##Proof``: the site reads one, the loader reads text.
_UNSPACED_HEADING = re.compile(r"(#{1,6})[^# \t]")
ARTICLE_ID_PATTERN = re.compile(r"af_[0-9a-f]{24}\Z")
_FRONTMATTER_KEYS = frozenset(
    {
        "article_id",
        "area",
        "navigation",
        "catalog",
        "declaration",
        "lean",
        "statement",
        "proof",
        "mathlib",
        "mathlib_declaration",
        "mathlib_file",
        "not_ready",
        "origin",
        "discussion",
        "review_approved",
        "open_statements",
        "published",
        "tracks_lean",
    }
)
#: The keys of an article's facts, which only its annotation in ``blueprint/links/`` gives; frontmatter keeps settings.
_FACT_KEYS = _FRONTMATTER_KEYS - _SETTINGS
#: The warning naming the articles whose frontmatter still holds facts.
UNREAD_FACTS = (
    "facts in frontmatter are not read since 0.8.0, only annotations in links/; reconcile them with each "
    "article's annotation and remove them from frontmatter, for these articles"
)
_FORMALIZED = "formalized"
_RETRACTED = "retracted"
_TRUE = frozenset({"true", "yes"})
_FALSE = frozenset({"false", "no"})
#: ``## Depends on`` carries the prerequisites needed to *state* a node;
#: ``## Proof depends on`` carries the extra prerequisites its *proof* needs.
#: Both are graph edges, mirroring where leanblueprint places ``\uses``.
_STATEMENT_SECTION = "depends on"
_PROOF_SECTION = "proof depends on"
#: ``## Informally uses`` names what the source's argument cites but the Lean
#: proof need not use. Its links resolve like dependencies, but derived status
#: never counts them, and one that cannot be used is a check warning.
_INFORMAL_SECTION = "informally uses"
_SOURCES_SECTION = "sources"
ATLAS_SCHEMA = "autoform-atlas/v1"
IMPLEMENTATION_NOTES_DIR = ".implementation-notes"
#: Transcriptions of the paper being formalised. Vault material, not chapters.
SOURCES_DIR = "sources"


class GraphValidationError(ValueError):
    """A blueprint could not be interpreted as a valid dependency graph."""

    def __init__(self, issues: list[str] | tuple[str, ...]) -> None:
        self.issues = tuple(issues)
        super().__init__("; ".join(self.issues))


class PublicationError(ValueError):
    """The requested static publication could expose or destroy local state."""

    def __init__(self, issues: Iterable[str]) -> None:
        self.issues = tuple(issues)
        super().__init__("; ".join(self.issues))


@dataclass(frozen=True, slots=True)
class Node:
    """One Markdown article in a blueprint.

    Only the ``statement``/``proof``/``mathlib``/``not_ready`` assertions are
    recorded here. Everything a reader thinks of as progress -- ready to state,
    ready to prove, fully proved -- is derived from the graph by
    :mod:`autoform_cli.status`, so it can never go stale.
    """

    id: str
    title: str
    path: Path
    dependencies: tuple[str, ...]
    statement_dependencies: tuple[str, ...] = ()
    proof_dependencies: tuple[str, ...] = ()
    #: ``## Informally uses`` links, less any already among ``dependencies``.
    informal_dependencies: tuple[str, ...] = ()
    kind: str = "node"
    lean: str | None = None
    declaration: str | None = None
    statement_formalized: bool = False
    #: ``statement: retracted``: a revision retracted the statement while
    #: ``lean:`` still names the old declaration, which stays in the build
    #: until Formalize restates the article.
    statement_retracted: bool = False
    proof_formalized: bool = False
    mathlib: bool = False
    mathlib_declaration: str | None = None
    mathlib_file: str | None = None
    not_ready: bool = False
    discussion: str | None = None
    origin: str | None = None
    sources: tuple[str, ...] = ()
    #: What else ``## Sources`` links to, in wrapped links, as
    #: :func:`~autoform_cli.markdown.markdown_links` defines them, such as one
    #: whose text wraps across lines. Check and audit did not read these
    #: before, so they warn about a problem with one (#325), and nothing else
    #: reads them.
    wrapped_sources: tuple[str, ...] = ()
    #: The warnings about headings the site reads otherwise than the loader,
    #: which check and render give unless the site shows the article as typed:
    #: one with no space after its ``#`` marks, which only the site reads as a
    #: heading, and, on an article published as its own page, one indented up
    #: to three spaces, which only the loader reads as one.
    site_heading_warnings: tuple[str, ...] = ()
    parent: str | None = None
    depth: int = 0
    article_id: str | None = None
    source_sha256: str | None = None
    #: What ``work`` reports as the article's revision: ``source_sha256``, with its annotation's facts folded in when
    #: one counts (:func:`~autoform_cli.annotations.article_revision`).
    article_revision: str | None = None
    catalog: str | None = None
    summary: str | None = None
    area: str | None = None
    #: The ``area`` the article itself records, before ``atlas.json`` fills an unset one into ``area``.
    recorded_area: str | None = None
    #: Presentation only: a collection is transparent in a mathematical
    #: overview; a source is a book or other provenance, not a peer topic.
    navigation: str | None = None
    #: Hash of the complete review surface a person approved. Kept as
    #: written, malformed or not, so loading never refuses one.
    review_approved: str | None = None

    @property
    def formalizable(self) -> bool:
        """Whether this article names a concrete Lean declaration."""
        return self.declaration is not None


@dataclass(frozen=True, slots=True)
class Graph:
    """A validated blueprint graph, keyed by stable node id."""

    blueprint_dir: Path
    nodes: dict[str, Node]
    #: ``open_statements: allowed`` in ``roadmap/README.md``: a theorem's
    #: statement may land with a ``sorry`` proof. Absent or ``forbidden`` keeps
    #: the strict policy, where CI rejects every ``sorry``.
    open_statements: bool = False
    #: Folders whose ``README.md`` says ``published: false``: check validates
    #: them, and render leaves them out of the site.
    unpublished: tuple[Path, ...] = ()
    #: ``tracks_lean: false`` in ``roadmap/README.md``: the project writes no
    #: Lean, so the site shows no Lean progress.
    tracks_lean: bool = True
    #: What check warns about from loading without failing: a project setting
    #: it ignores because it is misplaced or has an unknown value, then what
    #: ``blueprint/links/`` leaves out and the frontmatter ignored beside it,
    #: then the articles whose frontmatter facts are not read, each counted, a
    #: wrapped link, such as one whose text wraps across lines, into an
    #: unpublished folder, then ``## Informally uses`` links that
    #: do not resolve to another article, the heading written below a dependency
    #: heading, where its links count, a later H1, and a wrapped dependency
    #: loading would otherwise refuse, as it does not resolve, names its own
    #: article or closes a cycle.
    #: :func:`informal_cycle_warnings` adds the links whose target depends on
    #: the article.
    warnings: tuple[str, ...] = ()
    #: A digest of ``blueprint/links/``, or None without that folder: the
    #: annotations carry articles' facts, so revisions of the graph cover them.
    links_sha256: str | None = None
    #: With ``load_graph(site_reading=True)``, each warning about a link that
    #: reading links as the site does would count otherwise from 0.9.0, as
    #: ``(node id, warning)``; check gives them. Empty otherwise.
    site_reading_warnings: tuple[tuple[str, str], ...] = ()

    @property
    def edge_count(self) -> int:
        return sum(len(node.dependencies) for node in self.nodes.values())

    def children(self, node_id: str) -> tuple[str, ...]:
        """Return the direct contained articles of *node_id*."""
        return tuple(node.id for node in self.nodes.values() if node.parent == node_id)

    def lean_names(self) -> tuple[str, ...]:
        """Return the distinct ``lean:`` names, in node order."""
        return tuple(dict.fromkeys(name for node in self.nodes.values() for name in declaration_names(node.lean or "")))


@dataclass(frozen=True, slots=True)
class _ParsedNode:
    id: str
    title: str
    path: Path
    statement_targets: tuple[str, ...]
    proof_targets: tuple[str, ...]
    source_targets: tuple[str, ...]
    metadata: dict[str, str]
    summary: str | None
    informal_targets: tuple[str, ...] = ()
    #: The warnings about the article's headings, in the order they come, each
    #: with its kind, as :func:`_parse_node` names them.
    heading_warnings: tuple[tuple[str, str], ...] = ()
    #: Dependency targets named only by wrapped links, which check did not read
    #: before, so a problem with one warns (#325), and the sources such links add.
    wrapped_targets: frozenset[str] = frozenset()
    wrapped_sources: tuple[str, ...] = ()
    #: Each link read under one of the four sections, as ``(section, line, column, target)``, the column where its
    #: ``[`` stands on the line as written, and each H1 and H2 the loader reads, as ``(line, kind, name)``:
    #: ``"title"``, ``"h2"`` with its name casefolded, or a later ``"h1"``. Only the site-reading warnings use these
    #: (:mod:`autoform_cli.site_reading`).
    read_links: tuple[tuple[str, int, int, str], ...] = ()
    read_headings: tuple[tuple[int, str, str | None], ...] = ()


@dataclass(frozen=True, slots=True)
class _NodeSource:
    id: str
    path: Path
    text: str
    source_sha256: str


def _pack_site_shown(shown: object) -> list[object]:
    return [
        "OK",
        [
            [
                link.href,
                link.title,
                link.kind,
                link.section,
                link.line,
                link.column,
                None if link.span is None else [link.span[0], link.span[1]],
            ]
            for link in shown
        ],
    ]


def _unpack_site_shown(raw: object) -> tuple[bool, object]:
    from .markdown import SiteLink

    if not isinstance(raw, list) or len(raw) != 2:
        return False, None
    tag, body = raw
    if tag == "OK" and isinstance(body, list):
        links: list[SiteLink] = []
        for item in body:
            if not isinstance(item, list) or len(item) != 7:
                return False, None
            href, title, kind, section, line, col, span = item
            if (
                not isinstance(href, str)
                or (title is not None and not isinstance(title, str))
                or (kind is not None and not isinstance(kind, str))
                or (section is not None and not isinstance(section, str))
                or (line is not None and (not isinstance(line, int) or isinstance(line, bool)))
                or (col is not None and (not isinstance(col, int) or isinstance(col, bool)))
            ):
                return False, None
            span_t: tuple[int, int] | None = None
            if span is not None:
                if (
                    not isinstance(span, list)
                    or len(span) != 2
                    or not isinstance(span[0], int)
                    or not isinstance(span[1], int)
                ):
                    return False, None
                span_t = (span[0], span[1])
            links.append(SiteLink(href, title, kind, section, line, col, span_t))
        return True, links
    return False, None


def _pack_parsed_node(node: _ParsedNode) -> list[object]:
    return [
        node.title,
        list(node.statement_targets),
        list(node.proof_targets),
        list(node.source_targets),
        dict(node.metadata),
        node.summary,
        list(node.informal_targets),
        [list(w) for w in node.heading_warnings],
        sorted(node.wrapped_targets),
        list(node.wrapped_sources),
        [list(x) for x in node.read_links],
        [list(x) for x in node.read_headings],
    ]


def _unpack_parsed_node(node_id: str, path: Path, raw: object) -> _ParsedNode | None:
    if not isinstance(raw, list) or len(raw) != 12:
        return None
    title, stmt_t, proof_t, src_t, meta, summary, inf_t, hw, wt, ws, rl, rh = raw
    if not isinstance(title, str) or not isinstance(meta, dict) or (summary is not None and not isinstance(summary, str)):
        return None
    if not all(isinstance(k, str) and isinstance(v, str) for k, v in meta.items()):
        return None
    try:
        return _ParsedNode(
            node_id,
            title,
            path,
            tuple(str(x) for x in stmt_t),
            tuple(str(x) for x in proof_t),
            tuple(str(x) for x in src_t),
            dict(meta),
            summary,
            tuple(str(x) for x in inf_t),
            tuple((str(a), str(b)) for a, b in hw),
            frozenset(str(x) for x in wt),
            tuple(str(x) for x in ws),
            tuple((str(a), int(b), int(c), str(d)) for a, b, c, d in rl),
            tuple((int(a), str(b), None if c is None else str(c)) for a, b, c in rh),
        )
    except (TypeError, ValueError):
        return None


def load_graph(blueprint_dir: str | Path, *, frontmatter_facts: bool = False, site_reading: bool = False) -> Graph:
    """Load and validate Markdown nodes beneath *blueprint_dir*.

    An article takes its facts from its annotation in ``blueprint/links/``, and
    only the settings from its frontmatter; a warning names the articles whose
    frontmatter still holds facts. *frontmatter_facts* is only for the commands
    that move facts out of frontmatter, ``migrate links`` and ``links set``: with
    it, an article with no annotation takes its facts from its frontmatter, as
    before 0.8.0, so they can compare an article before and after the move.
    *site_reading*, for check, also reads each article's links as
    the site does and fills :attr:`Graph.site_reading_warnings`; the graph
    is the same either way.
    """

    given = Path(blueprint_dir).expanduser()
    if not os.path.isdir(given):
        raise GraphValidationError([f"blueprint directory does not exist: {given}"])
    # Resolved as its links are, even behind a link above it that cannot be read.
    blueprint = directory_path(given)
    if blueprint is None:
        raise GraphValidationError([f"blueprint directory cannot be resolved: {blueprint_dir}"])

    issues: list[str] = []
    parsed: list[_ParsedNode] = []
    canonical_ids: dict[Path, str] = {}
    node_ids: dict[str, Path] = {}
    sources, discovery_issues, warnings = _discover_nodes(blueprint)
    issues.extend(discovery_issues)
    article_ids: dict[str, str] = {}
    source_hashes = {source.id: source.source_sha256 for source in sources}
    policy_page = (blueprint / "roadmap" / "README.md").resolve()
    open_statements = False
    tracks_lean = True
    links = read_links(blueprint, {source.path: source.id for source in sources})
    annotated: set[str] = set()
    revisions: dict[str, str] = {}
    unread = Drops()
    unread_ids: set[str] = set()
    # The site's reading of each article whose links it may count otherwise, with the article's text.
    site_read: dict[str, tuple[str, object, bool]] = {}
    if site_reading:
        from . import site_reading as reading

        # A link into an unpublished folder counts wherever it stands, so then every article's reading is kept.
        keep_all = any(source.path.name == "README.md" and "published" in source.text for source in sources)

    _cache_mod = None
    _cache_state = None
    cache = None
    ns = "autoform.node_parse.v8"
    cached_nodes: dict[str, object] = {}
    to_store: list[tuple[str, object]] = []
    source_by_id: dict[str, _NodeSource] = {}
    rec_headroom = 0
    if os.environ.get("ATLAS_GRAPH_CACHE") == "1":
        from . import _check_cache as _cache_mod

        _cache_state = _cache_mod.enter_scope(blueprint.parent)
        cache = _cache_state[0]
        if cache is not None:
            _cache_int_limit = _cache_mod.int_max_str_digits()
            _cache_before_mods = set(sys.modules)
            if site_reading:
                # Key site-reading verdicts on actual remaining stack headroom so recursion-limit
                # changes in the same process never serve a stale SiteReadingError or miss one.
                rec_headroom = sys.getrecursionlimit() - _cache_mod.stack_depth()
    try:
        if cache is not None:
            wanted_keys: list[str] = []
            for s in sources:
                can = s.path.resolve()
                has_f = links is not None and links.facts.get(can) is not None
                wanted_keys.append(
                    f"{s.id}\0{s.source_sha256}\0{int(has_f)}\0{int(frontmatter_facts)}\0{int(site_reading)}\0{rec_headroom}\0{_cache_int_limit}"
                )
            cached_nodes = cache.get_many(ns, wanted_keys)

        for source in sources:
            canonical = source.path.resolve()
            if canonical in canonical_ids:
                issues.append(f"{source.id}: duplicates node {canonical_ids[canonical]!r}")
                continue
            if source.id in node_ids:
                issues.append(f"{source.id}: duplicate node id also used by {node_ids[source.id]}")
                continue
            if ARTICLE_ID_PATTERN.fullmatch(source.id):
                # Selectors and claim keys accept either form, so the two must not overlap.
                issues.append(f"{source.id}: node id has the form of an article_id; rename its file or directory")
                continue
            canonical_ids[canonical] = source.id
            node_ids[source.id] = canonical
            facts = None if links is None else links.facts.get(canonical)
            revisions[source.id] = article_revision(source.source_sha256, facts)
            if facts is not None:
                annotated.add(source.id)

            if cache is None:
                if frontmatter_facts and facts is None:
                    text, held_facts, held_other = source.text, False, False
                else:
                    text, held_facts, held_other = _settings_only(source.text, annotated=facts is not None)
                if held_facts:
                    unread.add(UNREAD_FACTS, source.id)
                    unread_ids.add(_parse_frontmatter(source.id, source.text.splitlines())[0].get("article_id", ""))
                if held_other:
                    ignored = "frontmatter beside an annotation is ignored, except " + ", ".join(sorted(_SETTINGS))
                    links.drops.add(ignored, source.id)
                node, node_issues = _parse_node(source.id, canonical, text)
                issues.extend(node_issues)
                if site_reading and node is not None:
                    shown = reading.read(text)
                    differs = reading.differs(node, shown)
                    if keep_all or differs:
                        site_read[node.id] = (text, shown, differs)
            else:
                from .markdown import SiteReadingError

                source_by_id[source.id] = source
                cache_key = (
                    f"{source.id}\0{source.source_sha256}\0{int(facts is not None)}\0"
                    f"{int(frontmatter_facts)}\0{int(site_reading)}\0{rec_headroom}\0{_cache_int_limit}"
                )
                hit_entry = cached_nodes.get(cache_key)
                hit_ok = False
                node = None
                node_issues = []
                held_facts = False
                held_other = False
                unread_id = ""
                if isinstance(hit_entry, list) and len(hit_entry) == 7:
                    hf, ho, uid, n_issues, raw_node, site_differs, raw_shown = hit_entry
                    if (
                        isinstance(hf, bool)
                        and isinstance(ho, bool)
                        and isinstance(uid, str)
                        and isinstance(n_issues, list)
                        and all(isinstance(x, str) for x in n_issues)
                        and isinstance(site_differs, bool)
                    ):
                        if raw_node is None:
                            node = None
                            hit_ok = True
                        else:
                            unpacked = _unpack_parsed_node(source.id, canonical, raw_node)
                            if unpacked is not None:
                                node = unpacked
                                hit_ok = True
                        if hit_ok and site_reading and node is not None and site_differs:
                            ok_shown, shown_val = _unpack_site_shown(raw_shown)
                            if ok_shown:
                                if frontmatter_facts and facts is None:
                                    txt = source.text
                                else:
                                    txt, _, _ = _settings_only(source.text, annotated=facts is not None)
                                site_read[node.id] = (txt, shown_val, True)
                            else:
                                hit_ok = False
                        if hit_ok:
                            held_facts, held_other, unread_id, node_issues = hf, ho, uid, n_issues
                            cache.stats.hits += 1
                if not hit_ok:
                    cache.stats.misses += 1
                    if frontmatter_facts and facts is None:
                        text, held_facts, held_other = source.text, False, False
                    else:
                        text, held_facts, held_other = _settings_only(source.text, annotated=facts is not None)
                    if held_facts:
                        unread_id = _parse_frontmatter(source.id, source.text.splitlines())[0].get("article_id", "")
                    node, node_issues = _parse_node(source.id, canonical, text)
                    site_differs = False
                    packed_shown: object = None
                    site_error = False
                    if site_reading and node is not None:
                        shown = reading.read(text)
                        site_differs = reading.differs(node, shown)
                        if isinstance(shown, SiteReadingError):
                            site_error = True
                            site_read[node.id] = (text, shown, site_differs)
                        elif site_differs:
                            site_read[node.id] = (text, shown, site_differs)
                            packed_shown = _pack_site_shown(shown)
                    if not site_error:
                        to_store.append(
                            (
                                cache_key,
                                [
                                    held_facts,
                                    held_other,
                                    unread_id,
                                    node_issues,
                                    None if node is None else _pack_parsed_node(node),
                                    site_differs,
                                    packed_shown,
                                ],
                            )
                        )
                if held_facts:
                    unread.add(UNREAD_FACTS, source.id)
                    unread_ids.add(unread_id)
                if held_other:
                    ignored = "frontmatter beside an annotation is ignored, except " + ", ".join(sorted(_SETTINGS))
                    links.drops.add(ignored, source.id)
                issues.extend(node_issues)

            if node is not None:
                for key, value in (facts or {}).items():
                    value, problem = _normalize_value(node.id, 0, key, value)
                    if problem:
                        # Without the line number frontmatter would have, the message says what the key accepts.
                        links.drops.add(REJECTED, f"{node.id} ({problem.removeprefix(f'{node.id}:0: ')})")
                    else:
                        node.metadata[key] = value
                article_id = node.metadata.get("article_id")
                if article_id is not None:
                    previous = article_ids.get(article_id)
                    # An annotation never refuses the vault (#325).
                    if previous is not None and (node.id in annotated or previous in annotated):
                        del node.metadata["article_id"]
                        links.drops.add("article IDs another article already uses are left out", f"{node.id} ({previous})")
                    elif previous is not None:
                        issues.append(
                            f"{node.id}: duplicate article_id {article_id!r} also used by {previous}"
                        )
                    else:
                        article_ids[article_id] = node.id
                policy = node.metadata.get("open_statements")
                if policy is not None:
                    if canonical != policy_page:
                        issues.append(
                            f"{node.id}: open_statements is a project policy; set it only in roadmap/README.md"
                        )
                    else:
                        open_statements = policy == "allowed"
                # Unlike open_statements and published, this setting never refuses a vault (#325): misplaced, or with a
                # value other than true or false, it is ignored with a warning.
                tracked = node.metadata.get("tracks_lean")
                if tracked is not None:
                    if canonical != policy_page:
                        warnings.append(
                            f"{node.id}: tracks_lean is a project setting, read only in roadmap/README.md; ignored here"
                        )
                    elif tracked.casefold() not in _TRUE | _FALSE:
                        warnings.append(f"{node.id}: tracks_lean accepts only true or false; ignored")
                    else:
                        tracks_lean = tracked.casefold() in _TRUE
                # A role that describes containers is ignored with a warning on a declaration article (#325).
                if node.metadata.get("navigation", "topic") != "topic" and "declaration" in node.metadata:
                    warnings.append(f"{node.id}: 'navigation' describes containers, not declaration articles; ignored here")
                    del node.metadata["navigation"]
                if "published" in node.metadata and (canonical.name != "README.md" or canonical == policy_page):
                    issues.append(
                        f"{node.id}: published is a folder setting; set it in a folder's README.md below roadmap/"
                    )
                parsed.append(node)

        if cache is not None and to_store and cache.modules_covered(_cache_before_mods):
            cache.put_many(ns, to_store)
    finally:
        if _cache_mod is not None and _cache_state is not None:
            _cache_mod.exit_scope(_cache_state)

    if links is not None:
        warnings.extend(links.drops.warnings())
    warnings.extend(unread.warnings())
    if issues:
        raise GraphValidationError(issues)
    # A note no command can use leaves the graph whole, so it is warned about, never refused (#325).
    warnings.extend(_implementation_note_warnings(blueprint, article_ids, node_ids, unread_ids))

    parents = _article_parents(parsed, blueprint / "roadmap")
    unpublished = tuple(sorted(node.path.parent for node in parsed if node.metadata.get("published") in _FALSE))
    if site_reading and unpublished and cache is not None:
        for pnode in parsed:
            if pnode.id not in site_read:
                src = source_by_id[pnode.id]
                has_facts = links is not None and links.facts.get(pnode.path) is not None
                if frontmatter_facts and not has_facts:
                    txt = src.text
                else:
                    txt, _, _ = _settings_only(src.text, annotated=has_facts)
                shown = reading.read(txt)
                site_read[pnode.id] = (txt, shown, reading.differs(pnode, shown))
    unpublished_issues, unpublished_warnings = _unpublished_link_issues(sources, unpublished)
    issues.extend(unpublished_issues)
    warnings.extend(unpublished_warnings)
    omitted = {node.id for node in parsed if any(_is_within(node.path, folder) for folder in unpublished)}
    nodes: dict[str, Node] = {}
    # The edges only wrapped links name, and what each article's informal links
    # resolve to.
    wrapped_edges: set[tuple[str, str]] = set()
    informal_named: dict[str, list[str]] = {}
    # Render leaves out unpublished folders, so it counts only published children.
    containers = {parent for node_id, parent in parents.items() if parent is not None and node_id not in omitted}
    for parsed_node in parsed:
        # Render shows a formalizable leaf or a module catalog in its chapter's
        # box, which reads an indented heading as the loader does.
        boxed = parsed_node.id not in containers and (
            parsed_node.metadata.get("declaration") is not None or parsed_node.metadata.get("catalog") is not None
        )
        warnings.extend(warning for warning, kind in parsed_node.heading_warnings if kind == "loader")
        site_headings = tuple(
            warning for warning, kind in parsed_node.heading_warnings if kind == "site" or (kind == "page" and not boxed)
        )
        one_line: set[str] = set()

        def resolve(
            targets: tuple[str, ...], node: _ParsedNode = parsed_node, one_line: set[str] = one_line
        ) -> list[str]:
            resolved: list[str] = []
            for target in targets:
                dependency, issue = _resolve_target(node, target, blueprint, canonical_ids)
                wrapped = target in node.wrapped_targets
                if issue is None and dependency == node.id:
                    issue = f"{node.id}: dependency on itself"
                if issue and wrapped:
                    warnings.append(f"{issue}; not counted")
                elif issue:
                    issues.append(issue)
                elif wrapped and dependency in omitted and node.id not in omitted:
                    continue  # not counted; _unpublished_link_issues warns, except below a fence that never closes
                else:
                    if not wrapped:
                        one_line.add(dependency)
                    if dependency not in resolved:
                        resolved.append(dependency)
            return resolved

        statement_dependencies = resolve(parsed_node.statement_targets)
        proof_dependencies = resolve(parsed_node.proof_targets)
        dependencies = list(statement_dependencies)
        dependencies.extend(
            dependency for dependency in proof_dependencies if dependency not in dependencies
        )
        wrapped_edges.update((parsed_node.id, dependency) for dependency in dependencies if dependency not in one_line)
        informal: list[str] = []
        for target in parsed_node.informal_targets:
            dependency, issue = _resolve_target(parsed_node, target, blueprint, canonical_ids, "informal target")
            if issue:
                warnings.append(issue)
            elif dependency == parsed_node.id:
                warnings.append(f"{parsed_node.id}: informally uses itself")
            elif dependency not in informal:
                informal.append(dependency)
        informal_named[parsed_node.id] = informal
        informal_dependencies = [dependency for dependency in informal if dependency not in dependencies]
        metadata = parsed_node.metadata
        nodes[parsed_node.id] = Node(
            id=parsed_node.id,
            title=parsed_node.title,
            path=parsed_node.path,
            dependencies=tuple(dependencies),
            statement_dependencies=tuple(statement_dependencies),
            proof_dependencies=tuple(proof_dependencies),
            informal_dependencies=tuple(informal_dependencies),
            kind="article",
            declaration=metadata.get("declaration"),
            catalog=metadata.get("catalog"),
            lean=metadata.get("lean"),
            statement_formalized=metadata.get("statement") == _FORMALIZED,
            statement_retracted=metadata.get("statement") == _RETRACTED,
            proof_formalized=metadata.get("proof") == _FORMALIZED,
            mathlib=metadata.get("mathlib") in _TRUE,
            mathlib_declaration=metadata.get("mathlib_declaration"),
            mathlib_file=metadata.get("mathlib_file"),
            not_ready=metadata.get("not_ready") in _TRUE,
            discussion=metadata.get("discussion"),
            origin=metadata.get("origin"),
            sources=tuple(dict.fromkeys(parsed_node.source_targets)),
            wrapped_sources=parsed_node.wrapped_sources,
            site_heading_warnings=site_headings,
            parent=parents[parsed_node.id],
            depth=_article_depth(parsed_node.id, parents),
            article_id=metadata.get("article_id"),
            source_sha256=source_hashes[parsed_node.id],
            article_revision=revisions[parsed_node.id],
            summary=parsed_node.summary,
            navigation=metadata.get("navigation"),
            area=metadata.get("area"),
            recorded_area=metadata.get("area"),
            review_approved=metadata.get("review_approved"),
        )

    for node_id, area in _atlas_assignments(blueprint, nodes)[0].items():
        nodes[node_id] = replace(nodes[node_id], area=area)
    if not issues:
        cycles = _find_cycles(nodes)
        # A cycle that an edge named only by wrapped links closes warns, and the edge is left out, since the
        # loader did not read those links before (#325). Any cycle left refuses, as before.
        looped = _looped_edges(nodes, wrapped_edges) if cycles else []
        for (source, dependency), path in looped:
            warnings.append(f"{source}: dependency on {dependency} not counted: it closes a cycle: {' -> '.join(path)}")
            node = nodes[source]
            remaining = tuple(other for other in node.dependencies if other != dependency)
            nodes[source] = replace(
                node,
                dependencies=remaining,
                statement_dependencies=tuple(other for other in node.statement_dependencies if other != dependency),
                proof_dependencies=tuple(other for other in node.proof_dependencies if other != dependency),
                # An informal link to it counts again, as it did before.
                informal_dependencies=tuple(other for other in informal_named[source] if other not in remaining),
            )
        issues.extend(_find_cycles(nodes) if looped else cycles)
    if issues:
        raise GraphValidationError(issues)
    site_warnings = (
        reading.warnings(
            site_read, {node.id: node for node in parsed}, nodes, informal_named, blueprint, canonical_ids, unpublished
        )
        if site_reading
        else ()
    )
    return Graph(
        blueprint_dir=blueprint,
        nodes=nodes,
        open_statements=open_statements,
        unpublished=unpublished,
        tracks_lean=tracks_lean,
        warnings=tuple(warnings),
        links_sha256=None if links is None else links.sha256,
        site_reading_warnings=tuple(site_warnings),
    )


def _unpublished_link_issues(
    sources: list[_NodeSource], unpublished: tuple[Path, ...]
) -> tuple[list[str], list[str]]:
    """Name each link from a published page into an unpublished folder, which the site lacks.

    Render rewrites a page's links as text, applying their ``..`` steps, so they
    are read that way here: a dependency, a source and a prose link alike.
    Returns the errors, then the warnings: a wrapped link, which the loader did
    not read before, is only warned about (#325).
    """
    issues: list[str] = []
    warnings: list[str] = []
    if not unpublished:
        return issues, warnings
    for source in sources:
        if any(_is_within(source.path, folder) for folder in unpublished):
            continue
        for _, _, target, wrapped in markdown_links(source.text):
            try:
                split = urlsplit(target)
            except ValueError:
                continue  # never a path into the folder; other checks report it
            spelled = Path(os.path.normpath(source.path.parent / unquote(split.path)))
            if not (split.scheme or split.netloc) and any(_is_within(spelled, folder) for folder in unpublished):
                found = warnings if wrapped else issues
                found.append(f"{source.id}: links to {target!r}, in an unpublished folder render omits")
    return issues, warnings


def unpublished_content(files: tuple[tuple[str, bytes], ...]) -> tuple[str, ...]:
    """The folders captured *files* mark ``published: false``, below
    ``roadmap/`` or ``sources/``.

    For render, which leaves those folders out before it loads the graph, and
    check's site warnings, which capture the same way. A roadmap README that
    cannot be read here fails ``load_graph`` too; the graph has no source
    notes, so it never reads the setting below ``sources/``, and
    :func:`unpublished_setting_issues` says when it does not take effect there.
    """
    folders = []
    for name, data in files:
        parts = name.split("/")
        if len(parts) > 2 and parts[0] in {"roadmap", "sources"} and parts[-1] == "README.md":
            try:
                metadata = _parse_frontmatter(name, data.decode("utf-8").splitlines())[0]
            except UnicodeError:
                continue
            if metadata.get("published") in _FALSE:
                folders.append(name.removesuffix("/README.md"))
    return tuple(folders)


#: A line that sets the ``published`` key, or tries to: another case, quotes, ``publish``.
_SETTING_LINE = re.compile(r"""\s*["']?(?P<key>publish(?:ed)?)["']?\s*:\s*(?P<value>.*)$""", re.IGNORECASE)
#: A value that reads as a yes or a no, even one the frontmatter refuses, such as one with a comment.
_YES_OR_NO = re.compile(r"""["']?(?:true|false|yes|no|on|off)["']?(?:\s+#.*)?\s*$""", re.IGNORECASE)
#: The same, read as a no.
_NO = re.compile(r"""["']?(?:false|no|off)["']?(?:\s+#.*)?\s*$""", re.IGNORECASE)


def unpublished_setting_issues(files: Sequence[tuple[str, bytes]]) -> list[str]:
    """Why each Markdown page under ``sources/`` that tries to set
    ``published`` does not, so the site publishes what it meant to keep off:
    a folder's README.md whose setting does not parse, and a no in
    ``sources/README.md``, another spelling of a README, or a note's
    frontmatter, where it takes no effect. A line in a code block or a
    comment sets nothing, and outside a README's frontmatter only a yes or a
    no reads as a setting, so a date or a sentence that starts with the word
    is left alone. Check's graph reads no source note, so nothing else
    reports these."""

    issues = []
    for name, data in files:
        parts = name.split("/")
        if len(parts) < 2 or parts[0] != "sources" or not parts[-1].casefold().endswith(PAGE_SUFFIXES):
            continue
        try:
            text = data.decode("utf-8")
        except UnicodeError:
            continue
        settings = [(index, found) for index, line in enumerate(content_lines(text)) if (found := _SETTING_LINE.match(line))]
        if not settings:
            continue
        lines = text.splitlines()
        front = frontmatter_end(lines)
        metadata, _end, found_issues = _parse_frontmatter(name, lines)
        if len(parts) > 2 and parts[-1] == "README.md":
            # Any try at the key in the frontmatter, or a yes or a no outside it.
            if "published" not in metadata and any(index < front or _YES_OR_NO.match(found["value"]) for index, found in settings):
                reasons = [issue for issue in found_issues if "publish" in issue.casefold()] or [
                    issue for issue in found_issues if "unterminated frontmatter" in issue
                ]
                reason = reasons[0] if reasons else f"{name}: sets published outside its frontmatter"
                issues.append(f"{reason}, so the site publishes the folder")
            continue
        readme = parts[-1].rpartition(".")[0].casefold() == "readme"
        first = next((index for index, line in enumerate(lines) if line.strip()), -1)
        # The site publishes the page or folder either way, so only a no
        # surprises; a note's publish key belongs to other tools, such as Obsidian Publish.
        if metadata.get("published") in _FALSE or any(
            (readme or found["key"].casefold() == "published")
            and _NO.match(found["value"])
            and (index < front or (readme and index == first))
            for index, found in settings
        ):
            issues.append(
                f"{name}: published takes effect only in the README.md of a folder below sources/, "
                f"so the site publishes {'the folder' if readme else 'the note'}"
            )
    return issues


def unpublished_node_ids(files: tuple[tuple[str, bytes], ...], folders: tuple[str, ...]) -> frozenset[str]:
    """The node IDs of the articles in *folders*, as ``_node_id`` names them: a folder's README is the folder.

    For render's atlas warnings, since atlas entries name node IDs, not
    article IDs.
    """
    return frozenset(
        name.removeprefix("roadmap/").removesuffix(".md").removesuffix("/README")
        for name, _data in files
        if name.startswith("roadmap/") and name.endswith(".md") and any(name.startswith(f"{folder}/") for folder in folders)
    )


def atlas_omissions(graph: Graph, unpublished: frozenset[str] = frozenset()) -> list[str]:
    """Say what ``blueprint/atlas.json`` asks for that loading ignored, for check, render and audit to warn about.

    Render's graph lacks the nodes in unpublished folders; *unpublished* names
    them, so their entries draw no warning there, as they draw none in check.
    """
    return _atlas_assignments(graph.blueprint_dir, graph.nodes, unpublished)[1]


def _atlas_assignments(
    blueprint: Path, nodes: dict[str, Node], unpublished: frozenset[str] = frozenset()
) -> tuple[dict[str, str], list[str]]:
    """Read the optional authored taxonomy: the areas it assigns, and what it leaves out.

    The file only assigns areas, so nothing in it stops a command. An article's
    own ``area:`` wins, the first area listing a node wins, and a file that is
    not readable ``autoform-atlas/v1`` JSON is ignored whole.
    """
    path = blueprint / "atlas.json"
    try:
        if not stat.S_ISREG(os.lstat(path).st_mode):
            return {}, ["ignored, since it is not a regular file inside the blueprint"]
        with path.open("rb") as handle:
            raw = handle.read()
    except FileNotFoundError:
        return {}, []
    except OSError as error:
        return {}, [f"ignored, since it cannot be read: {error.strerror}"]
    try:
        payload = json.loads(raw)
    except (ValueError, RecursionError) as error:
        return {}, [f"ignored, since it is not valid JSON: {error}"]
    if not isinstance(payload, dict) or payload.get("schema") != ATLAS_SCHEMA:
        return {}, [f"ignored, since its schema is not {ATLAS_SCHEMA!r}"]
    areas = payload.get("areas")
    if not isinstance(areas, dict):
        return {}, ["ignored, since its 'areas' is not an object"]
    assigned: dict[str, str] = {}
    omissions: list[str] = []
    for area, node_ids in areas.items():
        if not area.strip() or not isinstance(node_ids, list):
            omissions.append(f"area {area!r} is ignored; it needs a name and an array of roadmap node ids")
            continue
        for node_id in node_ids:
            if isinstance(node_id, str) and node_id in unpublished:
                continue
            if not isinstance(node_id, str) or node_id not in nodes:
                omissions.append(f"{node_id!r} under {area!r} is ignored, since no roadmap node has that id")
            elif node_id in assigned:
                omissions.append(f"{node_id!r} under {area!r} is ignored, since {assigned[node_id]!r} already holds it")
            elif nodes[node_id].area not in {None, area}:
                omissions.append(
                    f"{node_id!r} under {area!r} is ignored, since its annotation's area is {nodes[node_id].area!r}"
                )
            else:
                assigned[node_id] = area
    return assigned, omissions


def catalogs_without_ledger(graph: Graph) -> list[str]:
    """Name each module catalog with no ``## Sources`` link into ``blueprint/sources/``.

    The catalog contract asks for a declaration ledger there. A link that points
    there at no file, or at a hidden path, is a source link that check and audit
    report for every article, so this reads the links alone and touches no file.
    """
    sources = graph.blueprint_dir / "sources"
    return [
        node.id
        for node in graph.nodes.values()
        if node.catalog is not None and not any(_links_into(node.path, target, sources) for target in node.sources)
    ]


def _links_into(article: Path, target: str, directory: Path) -> bool:
    """Whether the local link ``target`` in ``article`` points beneath ``directory``."""
    try:
        split = urlsplit(target)
    except ValueError:
        return False
    if split.scheme or split.netloc or not split.path:
        return False
    return directory in Path(os.path.normpath(article.parent / unquote(split.path))).parents


def _containers(graph: Graph) -> frozenset[str]:
    """Index which articles contain others, so loops need not rescan the graph."""
    return frozenset(node.parent for node in graph.nodes.values() if node.parent is not None)


def _is_countable(graph: Graph, node_id: str, containers: frozenset[str]) -> bool:
    """Whether *node_id* is a formalization target the dashboards should count.

    A leaf, and a leaf that declares something. Counting every leaf made a
    fresh vault report "0 of 1 targets complete, 1 ready now": the roadmap
    landing page has no children yet, so it counted as an unstarted result, and
    the site claimed work existed before any had been planned. A module catalog
    declares nothing, so it never counts. A scope counts with is_scope_target
    instead, the only predicate that also counts a not-ready leaf that declares
    nothing (README, "What coverage completeness does and does not claim").
    """

    return node_id not in containers and graph.nodes[node_id].formalizable


def _countable(graph: Graph) -> list[str]:
    containers = _containers(graph)
    return [node_id for node_id in graph.nodes if _is_countable(graph, node_id, containers)]


def _module_inventories(
    graph: Graph,
    *,
    containers: frozenset[str] | None = None,
    node_ids: Iterable[str] | None = None,
) -> list[str]:
    """Return inventory leaves separately from mathematical targets."""
    containers = _containers(graph) if containers is None else containers
    candidates = graph.nodes if node_ids is None else node_ids
    return [
        node_id
        for node_id in candidates
        if node_id not in containers and graph.nodes[node_id].catalog == "module"
    ]


def _discover_nodes(blueprint: Path) -> tuple[list[_NodeSource], list[str], list[str]]:
    """Read the roadmap's articles; return them, the errors, and the warnings."""
    roadmap_root = blueprint / "roadmap"
    # A case-insensitive filesystem opens Roadmap/ as roadmap/, but render lists the folder
    # as spelled and a case-sensitive one finds none, so it is refused everywhere (#595).
    try:
        spellings = sorted(path.name for path in blueprint.iterdir() if path.name.casefold() == "roadmap")
    except OSError:
        spellings = []
    if spellings and "roadmap" not in spellings:
        hint = f"rename {spellings[0]} to roadmap (in Git: git mv through a temporary name)"
        return [], [f"roadmap directory does not exist: {roadmap_root}; {hint}"], []
    try:
        found = path_is(roadmap_root, stat.S_ISDIR)
    except OSError as error:
        return [], [f"cannot read roadmap directory {roadmap_root}: {error.strerror}"], []
    if not found:
        return [], [f"roadmap directory does not exist: {roadmap_root}"], []

    symlink_issues = roadmap_symlink_issues(blueprint)
    if symlink_issues:
        # Containment and ids are read from paths, so one symbolic link can make two
        # pages each other's parent; refuse the layout before anything is read.
        return [], symlink_issues, []

    issues: list[str] = []
    warnings: list[str] = []
    sources: list[_NodeSource] = []
    roadmap_root = roadmap_root.resolve()

    def unlistable(exc: OSError) -> None:
        issues.append(f"cannot list roadmap directory {exc.filename}: {exc.strerror}")

    # Unlike a glob, a walk reports each directory it cannot list. Render omits
    # hidden entries, so they are no part of the roadmap here either.
    entries: list[Path] = []
    for directory, directories, files in os.walk(roadmap_root, onerror=unlistable):
        for name in directories:
            if name.casefold() == IMPLEMENTATION_NOTES_DIR.casefold():
                misplaced = (Path(directory) / name).relative_to(roadmap_root.parent).as_posix()
                warnings.append(
                    f"{misplaced}: implementation notes directory belongs at the blueprint root, "
                    f"as {IMPLEMENTATION_NOTES_DIR}; nothing reads it here"
                )
        directories[:] = [name for name in directories if not name.startswith(".")]
        entries.extend(Path(directory, name) for name in files if not name.startswith("."))
    entries.sort()
    issues.sort()  # a walk visits directories in arbitrary order
    warnings.sort()
    for path in entries:
        if path.suffix != ".md" and path.name.casefold() != "readme.md":
            continue
        relative = path.relative_to(roadmap_root).as_posix()
        try:
            if not stat.S_ISREG(path.stat().st_mode):
                continue
            if path.name.casefold() == "readme.md" and path.name != "README.md":
                issues.append(
                    f"{relative}: noncanonical README filename; container pages must be named exactly README.md "
                    "for portable behavior on case-sensitive filesystems"
                )
            if path.suffix != ".md":
                continue
            content = path.read_bytes()
            text = content.decode("utf-8")
        except FileNotFoundError:
            continue  # removed since the walk
        except (OSError, UnicodeError) as exc:
            issues.append(f"{relative}: cannot read roadmap page: {exc}")
            continue
        node_id = _node_id(path, roadmap_root)
        canonical = path.resolve()
        if not _is_within(canonical, roadmap_root):
            issues.append(f"{node_id}: node file escapes the roadmap directory")
            continue
        sources.append(
            _NodeSource(node_id, canonical, text, hashlib.sha256(content).hexdigest())
        )

    issues.extend(_chapter_issues(roadmap_root))
    return sources, issues, warnings


def roadmap_symlink_issues(blueprint: Path) -> list[str]:
    """Report the symbolic links among ``roadmap/`` and the paths beneath it that are not hidden.

    Graph loading and runtime projection share this policy, so ``autoform check``
    accepts exactly the roadmaps the runtime does.
    """

    roadmap = blueprint / "roadmap"
    # os.path.islink is False for a path it cannot stat, which discovery then reports; Path.is_symlink raises
    # before 3.14.
    # Hidden entries, such as an editor's lock symlink, are no part of the roadmap.
    paths = [roadmap] if roadmap.is_symlink() else [
        path for path in sorted(roadmap.rglob("*")) if os.path.islink(path) and not _is_hidden_path(path, roadmap)
    ]
    return [f"roadmap contains a symbolic link: {path.relative_to(blueprint).as_posix()}" for path in paths]


def _chapter_issues(roadmap_root: Path) -> list[str]:
    """Reject a chapter directory that names no chapter.

    Containment is inferred from nested ``README.md`` articles, so a directory
    without one is invisible to the hierarchy: its pages attach to the root and
    the published book has no chapters at all. Every node still parses and
    every link still resolves, which is why this has to be asserted separately
    -- a real project reached publication with 71 of 72 articles at the root
    and a clean ``autoform check``.

    A load failure rather than an audit finding: audit is advisory, CI never
    runs it, and it reports after the fact. The layout decides what the book
    is, so it belongs at the gate every author and CI already pass through.

    Only directories directly under ``roadmap/`` are chapters. Deeper ones --
    the ``definitions/`` and ``theorems/`` buckets a chapter files its articles
    into -- are a filing convention, and need no chapter page of their own.

    The count is recursive even though the chapter page is not. A chapter whose
    articles all sit in those buckets, ``orphan/theorems/leaf.md`` with nothing
    beside it, has no direct Markdown at all; counting only direct children
    read that as an empty directory and let exactly the layout this rejects
    through, with the articles attaching to the root and never reaching the
    generated nav.
    """

    try:
        chapters = sorted(path for path in roadmap_root.iterdir() if path.is_dir() and not path.name.startswith("."))
    except OSError:
        return []
    issues = []
    for chapter in chapters:
        articles = [
            path for path in chapter.rglob("*.md") if os.path.isfile(path) and not _is_hidden_path(path, chapter)
        ]
        if not articles:
            continue
        if os.path.isfile(chapter / "README.md"):
            continue
        names = articles
        issues.append(
            f"{chapter.name}: chapter directory holds {len(names)} article(s) but no "
            f"README.md, so they attach to the roadmap root instead of a chapter; "
            f"add {chapter.name}/README.md with the chapter's H1 title"
        )
    return issues


def _implementation_note_warnings(
    blueprint: Path, article_ids: dict[str, str], node_ids: Collection[str], unread_ids: Collection[str]
) -> list[str]:
    """Validate hidden, per-article implementation notes.

    An article's note is ``<node id>.md``, its folders mirroring ``roadmap/``'s,
    so independent articles never share a file: a folder article's note is
    ``<folder>.md``, beside the folder of its articles' notes, and the root's
    ``roadmap.md``. A note named by an article's ``article_id`` is read too,
    until 0.9.0; an article with both is warned about. The hidden directory is
    already omitted by old and current renderers, keeping the format
    backward-compatible with pinned projects.
    """
    issues: list[str] = []
    try:
        aliases = [
            path.name
            for path in blueprint.iterdir()
            if path.name.casefold() == IMPLEMENTATION_NOTES_DIR.casefold()
            and path.name != IMPLEMENTATION_NOTES_DIR
        ]
    except OSError as error:
        return [f"cannot inspect implementation notes: {error}"]
    for alias in sorted(aliases):
        issues.append(
            f"{alias}: noncanonical implementation notes directory; "
            f"use exactly {IMPLEMENTATION_NOTES_DIR}"
        )

    root = blueprint / IMPLEMENTATION_NOTES_DIR
    if root.is_symlink():
        issues.append(
            f"{IMPLEMENTATION_NOTES_DIR}: implementation notes directory must not be a symlink"
        )
        return issues
    if not root.exists():
        return issues
    if not root.is_dir():
        issues.append(
            f"{IMPLEMENTATION_NOTES_DIR}: implementation notes path must be a directory"
        )
        return issues

    # Each folder's notes, then its folders, in order: a list, not recursion,
    # so folders nested however deep are read.
    folders = [(root, IMPLEMENTATION_NOTES_DIR)]
    named: dict[str, str] = {}
    legacy: list[tuple[str, str]] = []
    while folders:
        folder, shown = folders.pop()
        try:
            entries = sorted(folder.iterdir())
        except OSError as error:
            issues.append(f"{shown}: cannot read directory: {error}")
            continue
        inner = []
        for path in entries:
            relative = f"{shown}/{path.name}"
            # Hidden entries, such as an editor's lock symlink, are never notes.
            if path.name.startswith("."):
                continue
            try:
                mode = path.lstat().st_mode  # a folder that can be listed but not searched fails here
            except OSError as error:
                issues.append(f"{relative}: cannot read implementation note: {error}")
                continue
            if stat.S_ISDIR(mode):
                inner.append((path, relative))
                continue
            if not stat.S_ISREG(mode):
                issues.append(f"{relative}: implementation note must be a regular file")
                continue
            if path.suffix != ".md":
                issues.append(f"{relative}: implementation note must be named <node id>.md")
                continue
            name = relative[len(IMPLEMENTATION_NOTES_DIR) + 1 : -len(".md")]
            if name in node_ids:
                named[name] = relative
            elif name in article_ids:
                legacy.append((relative, article_ids[name]))
            elif name in unread_ids:
                continue  # its article_id is in unread frontmatter, whose warning names the command that moves it
            elif ARTICLE_ID_PATTERN.fullmatch(name):
                issues.append(
                    f"{relative}: implementation note names no roadmap article; restore the "
                    "article_id of an article that still exists, or delete the note after "
                    "moving anything still useful to a surviving article's note"
                )
                continue
            else:
                issues.append(
                    f"{relative}: implementation note names no roadmap article; move it to "
                    "<node id>.md for the article it is about, or delete it after moving "
                    "anything still useful to a surviving article's note"
                )
                continue
            try:
                text = path.read_text(encoding="utf-8")
            except (OSError, UnicodeError) as error:
                issues.append(f"{relative}: cannot read implementation note: {error}")
                continue
            if not text.replace("\ufeff", "").replace("\u200b", "").strip():
                issues.append(
                    f"{relative}: empty implementation note; delete it instead"
                )
        folders.extend(reversed(inner))
    for relative, node_id in legacy:
        if node_id in named:
            issues.append(
                f"{relative}: implementation note names the article {named[node_id]} is "
                "for; move anything still useful into that note and delete this one"
            )
    return issues


def _node_id(path: Path, roadmap_root: Path) -> str:
    relative = path.relative_to(roadmap_root)
    if relative.name == "README.md":
        parent = relative.parent.as_posix()
        return parent if parent != "." else "roadmap"
    return relative.with_suffix("").as_posix()


def _article_parents(parsed: list[_ParsedNode], roadmap_root: Path) -> dict[str, str | None]:
    """Infer strict single-parent containment from nested README articles."""
    # Node paths are resolved, and discovery refused every visible symbolic link
    # under roadmap/, so a README that is a node is found as spelled. A parent
    # comes before its child by folder depth, then a README before an article:
    # an article's parent is the README of its own folder or one above it, and a
    # README's the README of a folder above its own. So every chain of parents
    # ends, and none holds a cycle.
    by_path = {node.path: node.id for node in parsed}
    parents: dict[str, str | None] = {}
    for node in parsed:
        candidate = node.path.parent
        if node.path.name == "README.md":
            candidate = candidate.parent
        parent: str | None = None
        while _is_within(candidate, roadmap_root):
            readme = candidate / "README.md"
            if readme in by_path:
                parent = by_path[readme]
                break
            candidate = candidate.parent
        parents[node.id] = parent
    return parents


def _article_depth(node_id: str, parents: dict[str, str | None]) -> int:
    depth = 0
    parent = parents[node_id]
    while parent is not None:
        depth += 1
        parent = parents[parent]
    return depth


def _parse_node(node_id: str, path: Path, text: str) -> tuple[_ParsedNode | None, list[str]]:
    lines = text.splitlines()
    metadata, body_start, issues = _parse_frontmatter(node_id, lines)
    title: str | None = None
    # Where the first line the site reads as an H1 and the loader as text is,
    # and how to name it, for a missing title's error.
    unspaced_title: tuple[int, str] | None = None
    targets: dict[str, list[str]] = {
        _STATEMENT_SECTION: [],
        _PROOF_SECTION: [],
        _INFORMAL_SECTION: [],
        _SOURCES_SECTION: [],
    }
    section: str | None = None
    # Each with its kind: how the loader reads a heading ("loader"), a line the
    # site reads otherwise ("site"), or one only an article's own page reads
    # otherwise ("page").
    heading_warnings: list[tuple[str, str]] = []

    # Fences, comments and indented code are read as the page and the audit
    # read them, so a section a reader sees never loses its links here, and a
    # link the page shows as code is not read as one.
    body = mask_code_and_comments(lines[body_start:])
    # A reference link takes its target from a definition anywhere on the page;
    # a line read alone, only from one on a line of its own, as before.
    references, line_references = link_definitions(body), link_definitions(body, alone=True)
    # Links are read a block at a time, as the page reads them, so one can
    # wrap across lines, and each section's lines one at a time too, as the
    # loader read them before.
    alone: dict[str, list[str]] = {section: [] for section in targets}
    read_links: list[tuple[str, int, int, str]] = []
    read_headings: list[tuple[int, str, str | None]] = []
    for start, stop in text_blocks(body):
        block = "\n".join(body[start:stop])
        heading = _HEADING.match(block)
        number = body_start + start + 1
        # A line that starts with '#' is read alone, so the block is that line.
        # It stays text here, and its links count where they did.
        if unspaced := _UNSPACED_HEADING.match(block):
            heading_warnings.append(
                (
                    f"{node_id}: line {number}: the site reads '{block.strip()}' as a heading and autoform as text; "
                    "put a plain space after the '#' marks, or write '\\#' to keep it text",
                    "site",
                )
            )
            if unspaced_title is None and len(unspaced.group(1)) == 1:
                unspaced_title = (start, f"line {number}, '{block.strip()}',")
        if heading:
            level = len(heading.group(1))
            heading_text = heading.group(2).strip()
            if block.startswith(" "):
                heading_warnings.append(
                    (
                        f"{node_id}: line {number}: autoform reads '{block.rstrip()}' as a heading and the site as "
                        "text, since it is indented; remove the spaces before the '#', or write '\\#' to keep it text",
                        "page",
                    )
                )
            if level == 1 and title is None:
                title = heading_text
                section = None
                read_headings.append((number, "title", None))
            elif level == 2:
                heading_key = heading_text.casefold()
                section = heading_key if heading_key in targets else None
                read_headings.append((number, "h2", heading_key))
            else:
                if level == 1:
                    read_headings.append((number, "h1", None))
                    heading_warnings.append(
                        (
                            f"{node_id}: line {number}: '{block.strip()}' is a later H1, which stays in its section; "
                            "the first H1 is the title",
                            "loader",
                        )
                    )
                if section in (_STATEMENT_SECTION, _PROOF_SECTION) and heading_text.casefold() == _INFORMAL_SECTION:
                    # A deeper heading, like a later H1, stays inside the section above it, so these links count.
                    heading_warnings.append(
                        (
                            f"{node_id}: '{heading.group(1)} {heading_text}' is read as part of "
                            f"'## {section.capitalize()}', so its links count; write it as '## Informally uses'",
                            "loader",
                        )
                    )
            continue
        if section is not None:
            line_links = _line_links(body[start:stop], line_references)
            block_links = _block_links(body[start:stop], references)
            alone[section].extend(target for _, _, target in line_links)
            targets[section].extend(target for _, _, target in block_links)
            for index, column, target in (*line_links, *block_links):
                column = _written_column(lines[number + index - 1], body[start + index], column)
                read_links.append((section, number + index, column, target))

    if title is None:
        # Render takes the title from such a line even on a page shown as
        # typed. Below a fence that never closes, the line is code the author
        # meant, and the fence's warning names the fix.
        fence = first_unclosed_fence(lines[body_start:])
        hint = (
            f"; the site reads {unspaced_title[1]} as one: put a plain space after the '#'"
            if unspaced_title and (fence is None or unspaced_title[0] < fence)
            else ""
        )
        issues.append(f"{node_id}: missing H1 title{hint}")
    if issues:
        return None, issues
    # Every link the loader read before still counts, even one the page shows in
    # a code span over a line break (#325), but not one in a span the site pairs
    # on its own line. The links only a whole block shows come after them, and
    # under ``## Sources`` they stay apart, since only check and audit read them.
    named = {section: set(found) for section, found in alone.items()}
    added = {
        section: [target for target in found if target not in named[section]] for section, found in targets.items()
    }
    wrapped_dependencies = {*added[_STATEMENT_SECTION], *added[_PROOF_SECTION]}
    wrapped_dependencies -= named[_STATEMENT_SECTION] | named[_PROOF_SECTION]
    parsed = _ParsedNode(
        node_id,
        title,
        path,
        (*alone[_STATEMENT_SECTION], *added[_STATEMENT_SECTION]),
        (*alone[_PROOF_SECTION], *added[_PROOF_SECTION]),
        tuple(alone[_SOURCES_SECTION]),
        metadata,
        _extract_summary(body, references),
        (*alone[_INFORMAL_SECTION], *added[_INFORMAL_SECTION]),
        tuple(heading_warnings),
        frozenset(wrapped_dependencies),
        tuple(dict.fromkeys(added[_SOURCES_SECTION])),
        tuple(dict.fromkeys(read_links)),
        tuple(read_headings),
    )
    return parsed, []


def _extract_summary(body: list[str], references: dict[str, str], *, limit: int = 420) -> str | None:
    """Return the first reader-facing prose paragraph from a roadmap article.

    ``body`` is the article below its frontmatter with fences, comments and
    indented code already masked, and ``references`` its link definitions, so
    the summary reads what the page shows.
    """

    def unwrap(link: re.Match[str]) -> str:
        # Without a definition, the page shows a reference link's brackets as written.
        label = " ".join((link.group(2) or link.group(1)).lower().split())
        return link.group(1) if label in references else link.group(0)

    paragraph: list[str] = []
    excluded = False
    # The lines a definition above takes for its target and title, which the page shows nowhere.
    taken = 0
    for index, raw in enumerate(body):
        if index < taken:
            continue
        heading = _HEADING.match(raw)
        if heading:
            if paragraph:
                break
            excluded = len(heading.group(1)) == 2 and heading.group(2).strip().casefold() in {
                _STATEMENT_SECTION,
                _PROOF_SECTION,
                _INFORMAL_SECTION,
                _SOURCES_SECTION,
            }
            continue
        text = raw.strip()
        # The page ends a paragraph at a reference definition, as at a blank line.
        span = _definition_span(body[index : index + 3], 0)
        if not text or span:
            if paragraph:
                break
            taken = index + span
            continue
        if excluded or text.startswith(("- ", "* ", "+ ", "> ", "|", "$$", "\\[", "<div")):
            continue
        text = _MARKDOWN_LINK_TEXT.sub(r"\1", text)
        text = _REFERENCE_LINK_TEXT.sub(unwrap, text)
        if unescape(_strip_markup(text)).strip():
            paragraph.append(text)
    # Inline math may wrap across the paragraph's lines, so markup is read in the whole paragraph.
    text = "\n".join(paragraph)
    # A summary is one line, so a display formula inside the paragraph shows inline there.
    for display in reversed(list(_DISPLAY_MATH.finditer(_code_masked(text)))):
        text = text[: display.start()] + "\\(" + text[display.start(1) : display.end(1)] + "\\)" + text[display.end() :]
    summary = " ".join(unescape(_strip_markup(text)).split())
    if not summary:
        return None
    if len(summary) <= limit:
        return summary
    clipped = summary[: limit - 1].rsplit(" ", 1)[0]
    # A clip that would cut a formula or code span stops before it, so the summary opens none it doesn't close.
    for start, stop in _markup_spans(summary):
        if start < len(clipped) < stop:
            clipped = summary[:start] or summary[:stop]
            break
    return (clipped or summary[: limit - 1]).rstrip() + "…"


def _code_masked(text: str) -> str:
    """Return *text* with its code spans blanked, so the dollars and brackets in them open no formula."""
    return _CODE_SPAN.sub(_blank_code, text)


def _markup_spans(text: str) -> list[tuple[int, int]]:
    """Return the spans of *text*'s code spans and inline math, in order; code is read first, as the page reads it."""
    code = [match.span() for match in _CODE_SPAN.finditer(text) if match[1]]
    return sorted((*code, *(match.span() for match in _INLINE_MATH.finditer(_code_masked(text)))))


def _strip_markup(text: str) -> str:
    """Drop inline HTML and strong emphasis from *text*, but not from its code or math.

    A tag runs from ``<`` and a letter, ``/`` or ``!`` to ``>``, so stripping
    across inline math read ``For $0 <a$ and $r > 0$`` as one tag. Code spans,
    then inline math, are read first, as the page reads them.
    """

    def strip(prose: str) -> str:
        return _HTML_TAG.sub("", prose).replace("**", "").replace("__", "")

    parts: list[str] = []
    end = 0
    for start, stop in _markup_spans(text):
        # A code span inside inline math is already kept with it.
        if start < end:
            continue
        parts.extend((strip(text[end:start]), text[start:stop]))
        end = stop
    parts.append(strip(text[end:]))
    return "".join(parts)


def _settings_only(text: str, *, annotated: bool) -> tuple[str, bool, bool]:
    """*text* with its frontmatter's fact lines blanked, so lines keep their numbers, and every other line but a
    setting's too beside an annotation; and whether a fact line was blanked, and whether another was."""
    if not text.lstrip().startswith("---"):
        return text, False, False  # a page with no frontmatter is not split
    lines = text.splitlines(keepends=True)
    if lines[0].strip() != "---":
        return text, False, False
    end = next((index for index in range(1, len(lines)) if lines[index].strip() == "---"), None)
    if end is None:
        return text, False, False  # unterminated, which _parse_frontmatter reports
    facts = others = False
    for index in range(1, end):
        stripped = lines[index].strip()
        if not stripped or stripped.startswith("#"):
            continue
        key = stripped.split(":", 1)[0].strip()
        if key in _FACT_KEYS:
            lines[index], facts = "\n", True
        elif annotated and key not in _SETTINGS:
            lines[index], others = "\n", True
    return "".join(lines), facts, others


def _parse_frontmatter(node_id: str, lines: list[str]) -> tuple[dict[str, str], int, list[str]]:
    if not lines or lines[0].strip() != "---":
        return {}, 0, []

    issues: list[str] = []
    metadata: dict[str, str] = {}
    try:
        end = next(index for index in range(1, len(lines)) if lines[index].strip() == "---")
    except StopIteration:
        return {}, len(lines), [f"{node_id}: unterminated frontmatter"]

    for line_number, raw in enumerate(lines[1:end], start=2):
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if ":" not in stripped:
            issues.append(f"{node_id}:{line_number}: expected 'key: value' in frontmatter")
            continue
        key, value = (part.strip() for part in stripped.split(":", 1))
        if key not in _FRONTMATTER_KEYS:
            issues.append(f"{node_id}:{line_number}: unsupported frontmatter key {key!r}")
            continue
        if key in metadata:
            issues.append(f"{node_id}:{line_number}: duplicate frontmatter key {key!r}")
            continue
        value = _unquote_scalar(value)
        if not value:
            issues.append(f"{node_id}:{line_number}: empty frontmatter value for {key!r}")
            continue
        value, issue = _normalize_value(node_id, line_number, key, value)
        if issue:
            issues.append(issue)
            continue
        metadata[key] = value

    if "catalog" in metadata:
        for key in sorted(_CATALOG_DECLARATION_KEYS.intersection(metadata)):
            issues.append(
                f"{node_id}: 'catalog' cannot be combined with declaration-specific "
                f"frontmatter key {key!r}"
            )

    if metadata.get("statement") == _RETRACTED:
        if "lean" not in metadata:
            issues.append(
                f"{node_id}: statement: retracted needs the lean: declaration it retracts;"
                " without lean:, omit statement"
            )
        if metadata.get("proof") == _FORMALIZED:
            issues.append(f"{node_id}: proof: formalized needs statement: formalized, not retracted")
        if metadata.get("mathlib") in _TRUE:
            issues.append(
                f"{node_id}: a mathlib: true article cannot record statement: retracted; to retract it, also omit"
                " mathlib, mathlib_declaration and mathlib_file"
            )
    # Load errors rather than audit findings: CI never runs the audit, so either
    # state would otherwise publish as proved with no Lean statement behind it.
    # `mathlib: true` exempts neither.
    if metadata.get("proof") == _FORMALIZED and metadata.get("statement") not in {_FORMALIZED, _RETRACTED}:
        issues.append(f"{node_id}: proof: formalized needs statement: formalized")
    formalized = [key for key in ("statement", "proof") if metadata.get(key) == _FORMALIZED]
    if formalized and not declaration_names(metadata.get("lean", "")):
        if metadata.get("catalog") is not None:
            issues.append(
                f"{node_id}: {formalized[0]}: formalized on a module catalog needs the lean: names "
                "of the public declarations it inventories"
            )
        else:
            issues.append(f"{node_id}: {formalized[0]}: formalized needs the lean: declaration that formalizes it")
    return metadata, end + 1, issues


def _normalize_value(node_id: str, line_number: int, key: str, value: str) -> tuple[str, str | None]:
    """Canonicalize an assertion value, or explain why it is not one."""
    location = f"{node_id}:{line_number}"
    folded = value.casefold()
    if key == "article_id":
        if not ARTICLE_ID_PATTERN.fullmatch(value):
            return value, f"{location}: malformed article_id {value!r}"
        return value, None
    if key == "catalog":
        if folded != "module":
            return value, f"{location}: 'catalog' accepts only 'module'"
        return folded, None
    if key == "navigation":
        if folded not in {"topic", "collection", "source", "transparent", "module"}:
            return value, f"{location}: 'navigation' accepts topic, collection, source, transparent, or module"
        return folded, None
    if key == "statement":
        if folded not in {_FORMALIZED, _RETRACTED}:
            return value, (
                f"{location}: 'statement' accepts only {_FORMALIZED!r} or {_RETRACTED!r}; omit the key otherwise"
            )
        return folded, None
    if key == "proof":
        if folded != _FORMALIZED:
            return value, f"{location}: {key!r} accepts only {_FORMALIZED!r}; omit the key otherwise"
        return folded, None
    if key in {"mathlib", "not_ready", "published"}:
        if folded not in _TRUE | _FALSE:
            return value, f"{location}: {key!r} accepts only true or false"
        return folded, None
    if key == "origin":
        if folded not in {"cited", "bridged", "background"}:
            return value, f"{location}: 'origin' accepts cited, bridged, or background"
        return folded, None
    if key == "open_statements":
        if folded not in {"allowed", "forbidden"}:
            return value, f"{location}: 'open_statements' accepts allowed or forbidden"
        return folded, None
    return value, None


def _unquote_scalar(value: str) -> str:
    if len(value) >= 2 and value[0] == value[-1] and value[0] in {'"', "'"}:
        return value[1:-1]
    return value


def _resolve_target(
    node: _ParsedNode,
    target: str,
    blueprint: Path,
    canonical_ids: dict[Path, str],
    label: str = "dependency target",
) -> tuple[str | None, str | None]:
    try:
        split = urlsplit(target)
    except ValueError:
        return None, f"{node.id}: {label} must be a relative Markdown path: {target!r}"
    if split.scheme or split.netloc or split.query:
        return None, f"{node.id}: {label} must be a relative Markdown path: {target!r}"
    raw_path = unquote(split.path)
    if not raw_path:
        return None, f"{node.id}: {label} must name a Markdown file: {target!r}"
    if "\x00" in raw_path:
        return None, f"{node.id}: {label} contains an invalid path: {target!r}"
    relative = Path(raw_path)
    if relative.is_absolute() or relative.suffix != ".md":
        return None, f"{node.id}: {label} must be a relative .md file: {target!r}"

    # A path that leaves the blueprint as spelled escapes it; nothing outside is looked at.
    spelled = Path(os.path.normpath(node.path.parent / relative))
    if not _is_within(spelled, blueprint):
        return None, f"{node.id}: {label} escapes the blueprint directory: {target!r}"
    # Render's copy has no hidden folder, so it cannot step through one and back out either.
    if any(part.startswith(".") and part != ".." for part in relative.parts):
        return None, f"{node.id}: {label} names a hidden path, which render omits: {target!r}"
    # Node paths are resolved, and discovery refused every link under roadmap/.
    # So ".." steps that stay in roadmap/, then plain names, reach a node as
    # spelled; anything else is looked up on disk below. Windows paths compare
    # without case, which a case-sensitive folder does not, so there the disk decides.
    steps = raw_path.split("/")
    up = next((n for n, step in enumerate(steps) if step != ".."), len(steps))
    roadmap = blueprint / "roadmap"
    if (
        os.name != "nt"
        and all(step and not step.startswith(".") for step in steps[up:])
        and _is_within(node.path.parent, roadmap)
        and up <= len(node.path.parent.parts) - len(roadmap.parts)
    ):
        dependency = canonical_ids.get(node.path.parents[up].joinpath(*steps[up:]))
        if dependency is not None:
            return dependency, None
    resolved = resolved_path(node.path.parent / relative)
    if resolved is None:
        # The kernel reaches a file behind a link only `readlink` refuses.
        why = "cannot be resolved" if os.path.exists(node.path.parent / relative) else "does not exist"
        return None, f"{node.id}: {label} {why}: {target!r}"
    if not _is_within(resolved, blueprint):
        return None, f"{node.id}: {label} escapes the blueprint directory: {target!r}"
    # Before Python 3.14, `Path.is_file` raises under an unreadable directory.
    if not os.path.isfile(resolved):
        return None, f"{node.id}: {label} does not exist: {target!r}"
    dependency = canonical_ids.get(resolved)
    if dependency is None:
        return None, f"{node.id}: {label} is not a node: {target!r}"
    return dependency, None


def _looped_edges(
    nodes: dict[str, Node], wrapped_edges: set[tuple[str, str]]
) -> list[tuple[tuple[str, str], list[str]]]:
    """The edges only wrapped links name that close a cycle, each with its cycle.

    An edge closes one when its dependency leads back to its article: first
    through edges named on one line alone, then, among the edges left, through
    any. A wrapped link that closes a cycle through one-line edges so leaves
    the other wrapped edges on that cycle counted.
    """
    edges = {
        node_id: [dependency for dependency in node.dependencies if (node_id, dependency) not in wrapped_edges]
        for node_id, node in nodes.items()
    }

    def closing(candidates: set[tuple[str, str]]) -> list[tuple[tuple[str, str], list[str]]]:
        found = [(edge, _dependency_path(edges, edge[1], edge[0])) for edge in sorted(candidates)]
        return [(edge, [edge[0], *path]) for edge, path in found if path]

    first = closing(wrapped_edges)
    rest = wrapped_edges.difference(edge for edge, _ in first)
    for source, dependency in sorted(rest):
        edges[source].append(dependency)
    return sorted(first + closing(rest))


def _dependency_path(edges: Mapping[str, Sequence[str]], start: str, goal: str) -> list[str]:
    """A shortest chain of *edges*, each article's dependencies, from *start* to *goal*, or an empty list."""
    # Breadth first, so the path named is a shortest one.
    previous: dict[str, str | None] = {start: None}
    queue = deque([start])
    while queue and goal not in previous:
        current = queue.popleft()
        for dependency in edges[current]:
            if dependency not in previous:
                previous[dependency] = current
                queue.append(dependency)
    path: list[str] = []
    step = goal if goal in previous else None
    while step is not None:
        path.append(step)
        step = previous[step]
    return path[::-1]


def _find_cycles(nodes: dict[str, Node]) -> list[str]:
    state: dict[str, int] = {}
    stack: list[str] = []
    stack_indexes: dict[str, int] = {}
    issues: list[str] = []
    seen_issues: set[str] = set()

    for root_id in sorted(nodes):
        if state.get(root_id, 0) != 0:
            continue
        state[root_id] = 1
        stack_indexes[root_id] = len(stack)
        stack.append(root_id)
        frames = [(root_id, 0)]
        while frames:
            node_id, dependency_index = frames[-1]
            dependencies = nodes[node_id].dependencies
            if dependency_index == len(dependencies):
                frames.pop()
                stack.pop()
                stack_indexes.pop(node_id)
                state[node_id] = 2
                continue

            dependency = dependencies[dependency_index]
            frames[-1] = (node_id, dependency_index + 1)
            dependency_state = state.get(dependency, 0)
            if dependency_state == 0:
                state[dependency] = 1
                stack_indexes[dependency] = len(stack)
                stack.append(dependency)
                frames.append((dependency, 0))
            elif dependency_state == 1:
                cycle = stack[stack_indexes[dependency] :] + [dependency]
                message = f"dependency cycle: {' -> '.join(cycle)}"
                if message not in seen_issues:
                    seen_issues.add(message)
                    issues.append(message)
    return issues


def informal_cycle_warnings(graph: Graph) -> list[str]:
    """Name each informal link whose target depends on its article, through counted edges.

    Status never reads the link, so it closes no cycle there; drawn beside the
    dependencies, it would. Only check reports these, so loading does not pay
    for the searches.
    """
    edges = {node_id: node.dependencies for node_id, node in graph.nodes.items()}
    issues: list[str] = []
    for node in graph.nodes.values():
        for target in node.informal_dependencies:
            if path := _dependency_path(edges, target, node.id):
                issues.append(f"{node.id}: informally uses {target}, which depends on it: {' -> '.join(path)}")
    return issues


__all__ = [
    "Graph",
    "GraphValidationError",
    "Node",
    "PublicationError",
    "atlas_omissions",
    "catalogs_without_ledger",
    "load_graph",
    "unpublished_content",
    "unpublished_setting_issues",
    "unpublished_node_ids",
]
