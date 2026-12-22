"""The open statements' contract, checked on random roadmaps.

PR #115 lets a theorem's statement land with a ``sorry`` proof when
``roadmap/README.md`` sets ``open_statements: allowed``. Two readers must then
agree on what that means: the derived status (``derive``) and the work frontier
(``list_ready_work``). The property test writes seeded random roadmaps under
both policies and checks each reader against the other and against the
semantics stated here.
"""

from __future__ import annotations

import random
import re
from dataclasses import dataclass
from pathlib import Path

import pytest

from autoform_cli.graph import load_graph
from autoform_cli.runtime import load_runtime_graph
from autoform_cli.status import STATES, derive
from autoform_cli.work import WorkError, list_ready_work
from tests.facts_fixture import write_annotated


_SEEDS = range(80)
_POLICIES = ("forbidden", "allowed")


@dataclass(frozen=True)
class _Spec:
    """One generated article: its frontmatter and its typed dependency links."""

    name: str
    declaration: str | None = None
    statement: str | None = None
    proof: bool = False
    mathlib: bool = False
    not_ready: bool = False
    lean: str | None = None
    article_id: str | None = None
    statement_dependencies: tuple[str, ...] = ()
    proof_dependencies: tuple[str, ...] = ()

    @property
    def dependencies(self) -> tuple[str, ...]:
        return self.statement_dependencies + tuple(
            name for name in self.proof_dependencies if name not in self.statement_dependencies
        )


def _generate(rng: random.Random) -> list[_Spec]:
    """Return a random roadmap in dependency order; file names are shuffled."""
    count = rng.randint(2, 8)
    names = [f"a{index}" for index in rng.sample(range(count), count)]
    specs: list[_Spec] = []
    for index, name in enumerate(names):
        declaration = rng.choices(["theorem", "def", None], weights=[6, 3, 1])[0]
        mathlib = rng.random() < 0.15
        lean = None
        if rng.random() < 0.6:
            lean = f"Gen.{name}" if rng.random() < 0.8 else f"Gen.{name}, Gen.{name}_aux"
        statements = [None, "formalized"] + (["retracted"] if lean and not mathlib else [])
        statement = rng.choices(statements, weights=[35, 45, 20][: len(statements)])[0]
        # The loader requires lean: for a formalized statement or proof.
        if statement == "formalized" and lean is None:
            lean = f"Gen.{name}"
        statement_dependencies: list[str] = []
        proof_dependencies: list[str] = []
        for earlier in names[:index]:
            roll = rng.random()
            if roll < 0.2 or 0.35 <= roll < 0.4:
                statement_dependencies.append(earlier)
            if 0.2 <= roll < 0.4:
                proof_dependencies.append(earlier)
        specs.append(
            _Spec(
                name=name,
                declaration=declaration,
                statement=statement,
                proof=statement == "formalized" and rng.random() < 0.35,
                mathlib=mathlib,
                not_ready=rng.random() < 0.1,
                lean=lean,
                article_id=f"af_{index + 1:024x}" if rng.random() < 0.95 else None,
                statement_dependencies=tuple(statement_dependencies),
                proof_dependencies=tuple(proof_dependencies),
            )
        )
    return specs


def _write_roadmap(project: Path, specs: list[_Spec], policy: str) -> None:
    roadmap = project / "blueprint" / "roadmap"
    roadmap.mkdir(parents=True)
    (roadmap / "README.md").write_text(f"---\nopen_statements: {policy}\n---\n\n# Roadmap\n", encoding="utf-8")
    for spec in specs:
        metadata = [
            f"{key}: {value}"
            for key, value in (
                ("article_id", spec.article_id),
                ("declaration", spec.declaration),
                ("statement", spec.statement),
                ("proof", "formalized" if spec.proof else None),
                ("mathlib", "true" if spec.mathlib else None),
                ("not_ready", "true" if spec.not_ready else None),
                ("lean", spec.lean),
            )
            if value is not None
        ]
        lines = ["---", *metadata, "---", "", f"# Article {spec.name}", "", "A precise statement."]
        for heading, targets in (
            ("Depends on", spec.statement_dependencies),
            ("Proof depends on", spec.proof_dependencies),
        ):
            if targets:
                lines.extend(["", f"## {heading}", "", *(f"- [{target}]({target}.md)" for target in targets)])
        write_annotated(roadmap / f"{spec.name}.md", "\n".join(lines) + "\n")


def _is_open(spec: _Spec) -> bool:
    """Whether *spec* is an open statement: a theorem, not proved, that is stated or records ``statement: retracted``,
    so its Lean proof is the ``sorry``. Either way it names ``lean:``, which the loader requires."""
    proved = spec.proof or spec.mathlib
    return spec.declaration != "def" and not proved and spec.statement in ("formalized", "retracted")


def _onward(spec: _Spec) -> tuple[str, ...]:
    """What Lean code reaching *spec* reaches through it: every dependency of a proved article and of a definition
    naming ``lean:``, whose bodies are in the build; only the statement prerequisites of an open statement, since its
    proof is the ``sorry``; and nothing through an unstated theorem or a Mathlib article."""
    if spec.mathlib:
        return ()
    if spec.proof or (spec.declaration == "def" and spec.lean):
        return spec.dependencies
    return spec.statement_dependencies if _is_open(spec) else ()


def _reached(by_name: dict[str, _Spec], names: tuple[str, ...]) -> frozenset[str]:
    """The open statements a search from *names* reaches, going on from each article as :func:`_onward` says."""
    reached: set[str] = set()
    pending = list(names)
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(_onward(by_name[name]))
    return frozenset(name for name in reached if _is_open(by_name[name]))


def _open_statements(specs: list[_Spec], open_policy: bool) -> dict[str, frozenset[str]]:
    """The open statements each article's proof rests on, from the articles' facts alone: those a search from its
    dependencies reaches. A Mathlib article rests on nothing, and the strict policy has no open statements."""
    by_name = {spec.name: spec for spec in specs}
    return {
        spec.name: _reached(by_name, spec.dependencies) if open_policy and not spec.mathlib else frozenset()
        for spec in specs
    }


def _check_roadmap(project: Path, specs: list[_Spec], policy: str, seen: set[str]) -> None:
    open_policy = policy == "allowed"
    by_name = {spec.name: spec for spec in specs}
    graph = load_graph(project / "blueprint")
    assert graph.open_statements is open_policy
    statuses = derive(graph)
    assert set(statuses) == {"roadmap", *by_name}
    expected_assumes = _open_statements(specs, open_policy)

    def proved_by_frontmatter(name: str) -> bool:
        spec = by_name[name]
        return spec.proof or spec.mathlib or (spec.declaration == "def" and spec.statement == "formalized")

    def transitive(name: str) -> set[str]:
        found: set[str] = set()
        pending = list(by_name[name].dependencies)
        while pending:
            dependency = pending.pop()
            if dependency not in found:
                found.add(dependency)
                pending.extend(by_name[dependency].dependencies)
        return found

    for spec in specs:
        status = statuses[spec.name]
        seen.add(f"{policy}:{status.key}")
        assert status.proved == proved_by_frontmatter(spec.name)
        assert status.fully_proved == (
            status.proved and all(statuses[name].fully_proved for name in spec.dependencies)
        )
        # 1. Fully proved means every prerequisite, however far down, is proved in
        # its own frontmatter, and nothing is assumed.
        if status.fully_proved:
            assert all(proved_by_frontmatter(name) for name in transitive(spec.name)), spec.name
            assert status.assumes == ()
        # 2. and 3. Assuming an open statement rules out fully proved, and a
        # proved article that assumes one is exactly a conditional one.
        if status.assumes:
            assert not status.fully_proved
        assert (status.key == "conditional") == (status.proved and bool(status.assumes)), spec.name
        # 4. The strict policy has no open statements to assume.
        if not open_policy:
            assert status.assumes == ()
        assert set(status.assumes) == expected_assumes[spec.name], spec.name
        assert list(status.assumes) == sorted(status.assumes)
        # 10. A theorem that was never stated is nobody's assumption.
        if spec.statement is None:
            assert all(spec.name not in other.assumes for other in statuses.values())
        # 11. An open statement passes on what its statement prerequisites reach, not what its missing proof would
        # use. The seeds must give one a dependent and proof prerequisites that reach other open statements, or a
        # derive that passed both on would go unseen.
        for name in spec.dependencies if open_policy else ():
            dependency = by_name[name]
            if _is_open(dependency) and _reached(by_name, dependency.proof_dependencies) - _reached(
                by_name, dependency.statement_dependencies
            ):
                seen.add("contract:open-proof-prerequisite")
        # 6. Waiting on nothing means proved, or ready for the next phase.
        ready = status.can_prove if status.stated else status.can_state
        assert (status.waiting_on == ()) == (status.proved or ready), spec.name

    runtime = load_runtime_graph(project)
    nodes = {node.id: node for node in runtime.nodes}
    for spec in specs:
        assert nodes[spec.name].dispatchable == (spec.declaration is not None)

    # 5. The work list offers exactly the ready phases derive reports, on
    # formalizable leaves with an article_id that are not marked not_ready; an
    # unfinished leaf without an article_id stops the whole list instead.
    missing = [
        spec.name
        for spec in specs
        if spec.declaration is not None
        and not spec.mathlib
        and not statuses[spec.name].proved
        and spec.article_id is None
    ]
    if missing:
        seen.add("work:missing-article-id")
        with pytest.raises(
            WorkError, match=re.escape(", ".join(sorted(missing)) + " (give each one's annotation its permanent `id`)")
        ):
            list_ready_work(project)
    else:
        frontier = list_ready_work(project)
        assert frontier.open_statements is open_policy
        offered = {item.node_id: item for item in frontier.items}
        expected = {
            spec.name: "proof" if statuses[spec.name].stated else "statement"
            for spec in specs
            if spec.declaration is not None
            and spec.article_id is not None
            and not spec.not_ready
            and not statuses[spec.name].proved
            and (statuses[spec.name].can_prove if statuses[spec.name].stated else statuses[spec.name].can_state)
        }
        assert {name: item.phase for name, item in offered.items()} == expected
        for name, item in offered.items():
            seen.add(f"work:{item.phase}")
            status = statuses[name]
            assert (item.state, item.assumes, item.blockers) == (status.key, status.assumes, ())
            assert item.claim_target == by_name[name].article_id
            assert item.revision == (by_name[name].statement == "retracted")


def test_random_roadmaps_keep_the_open_statements_contract(tmp_path: Path) -> None:
    seen: set[str] = set()
    for seed in _SEEDS:
        rng = random.Random(seed)
        specs = _generate(rng)
        for policy in _POLICIES:
            project = tmp_path / f"{seed}-{policy}"
            _write_roadmap(project, specs, policy)
            try:
                _check_roadmap(project, specs, policy, seen)
            except AssertionError as error:
                raise AssertionError(f"seed {seed}, policy {policy}: {error}") from error

    # The seeds are fixed, so this only guards against a generator change that
    # stops exercising a state or a branch.
    expected = {f"forbidden:{state.key}" for state in STATES if state.key != "conditional"}
    expected |= {f"allowed:{state.key}" for state in STATES}
    expected |= {"work:statement", "work:proof", "work:missing-article-id"}
    expected |= {"contract:open-proof-prerequisite"}
    assert expected <= seen, sorted(expected - seen)
