<h1 align="center"><picture><source media="(prefers-color-scheme: dark)" srcset="web/static/img/atlas-mark-dark.svg"><img src="web/static/img/atlas-mark.svg" alt="" height="40" align="top"></picture> ATLAS</h1>

<p align="center">Mapping and formalizing mathematics to accelerate scientific discovery</p>

<p align="center">
  <a href="https://github.com/facebookresearch/atlas-lean/actions/workflows/ci.yml"><img src="https://github.com/facebookresearch/atlas-lean/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI status" /></a>
  <a href="https://github.com/leanprover/lean4/releases/tag/v4.36.0"><img src="https://img.shields.io/badge/Lean-v4.36.0-blue" alt="Lean v4.36.0" /></a>
</p>

ATLAS is a map of mathematical results and a library of proofs checked by Lean, a proof
assistant. You can [use the library](docs/using-atlas-lean.md) in your own Lean project,
or [contribute](CONTRIBUTING.md) a statement, a proof or a review.

> [!TIP]
> Explore ATLAS on its website:
> [facebookresearch.github.io/atlas-lean](https://facebookresearch.github.io/atlas-lean/).

## Vision

Our goal is to formalize all of mathematics as fast as possible. This gives AI a
checked foundation for research, and makes mathematics easy to find, understand and
learn. A scientist should be able to find a result, see what it assumes, reuse its
proof, and see what remains to be proved.

## How it works

The [graph](graph/README.md) connects mathematical results. Each page states
one result in ordinary mathematical language, credits its source, and links
to its prerequisites. Follow those links to see what to learn first, or follow
them in reverse to see what a proof would unlock.

Here is one step of a proof in the library. How closely does a
[product of quantum gates](library/MathlibExt/QuantumInformation/Finite/InstructionNets.lean)
approximate a target matrix? A reference point lies within ε/2 of the target,
and the product lies within ε/2 of that point. Mathlib's triangle inequality,
`dist_triangle`, puts the product within ε of the target.

Lean checks the proof of the formal statement. [Reviewers](docs/contributing/formalising.md#mathematical-faithfulness)
check that the statement captures the intended claim. Did we use the right
distance between matrices? Did we add an assumption that rules out a hard case?

People choose [which areas come first](docs/contributing/picking-work.md#which-areas-come-first).
People and AI agents [break down broad topics](docs/graph/pages.md#expanding-a-node),
write statements in Lean, and prove them.
[A result waits](docs/graph/README.md#when-a-result-becomes-a-task) until its
prerequisites are in place. Open problems appear as targets, not as proofs.

## Contributing

Writing Lean is only one way to help: you can also check a page against its
source, review an area, or propose a target.
[CONTRIBUTING.md](CONTRIBUTING.md) explains how, and
the [review guide](docs/contributing/reviewing.md) says what a review checks.
To bring AI agents, point them at this repository: they start at
[AGENTS.md](AGENTS.md). The [documentation](docs/README.md) lists every guide.

## Repository layout

The repository is organized into these folders:

| Folder | Purpose |
| --- | --- |
| [`library/`](library/) | The Lean libraries below, with their tests in `library/tests/` |
| [`publications/`](publications/README.md) | Papers formalized in ATLAS, one folder per paper |
| [`verified-software/`](verified-software/README.md) | Results of software verification: proofs about specific programs |
| [`graph/`](graph/README.md) | The dependency graph's pages, from which the website's graph is built |
| [`web/`](web/README.md) | The website's code, a Docusaurus site |
| [`autoform/`](autoform/) | Autoform, the command-line tool to claim, hand in and review work and to check the graph |
| [`docs/`](docs/README.md) | Guides for contributors and agents |
| [`scripts/`](scripts/README.md) | Repository checks and tools |

## Libraries

The root Lake package is organized into the following libraries. A module's name
does not include `library/`: `MathlibExt.Topology.Foo` is the file
`library/MathlibExt/Topology/Foo.lean`.

| Directory | Purpose |
| --- | --- |
| [`library/MathlibExt/`](library/MathlibExt/README.md) | Reusable, fully proved extensions to Mathlib |
| [`library/tests/MathlibExtTest/`](library/tests/MathlibExtTest/README.md) | Tests, benchmarks, and diagnostics for `MathlibExt` |
| [`library/CSLibExt/`](library/CSLibExt/README.md) | Reusable, fully proved computer-science developments built on `MathlibExt` |
| [`library/tests/CSLibExtTest/`](library/tests/CSLibExtTest/README.md) | Tests and diagnostics for `CSLibExt` |
| [`library/PhyslibExt/`](library/PhyslibExt/README.md) | Reusable, fully proved physics developments built on Physlib |
| [`library/tests/PhyslibExtTest/`](library/tests/PhyslibExtTest/README.md) | Tests and diagnostics for `PhyslibExt` |
| [`library/Domains/`](library/Domains/README.md) | Proved models specific to an application domain |
| [`library/tests/DomainsTest/`](library/tests/DomainsTest/README.md) | Tests and diagnostics for domain models |
| [`library/WantedExt/`](library/WantedExt/README.md) | WantedExt holds target statements: established results awaiting Lean proofs, and open problems. |

To use Atlas-Lean from your own Lean project, see [Using Atlas-Lean](docs/using-atlas-lean.md).

## Related projects

- [Mathlib](https://github.com/leanprover-community/mathlib4) is the
  community library of mathematics in Lean. The graph starts from it, and
  [`library/MathlibExt/`](library/MathlibExt/README.md) holds proved results not yet in it.
- [CSLib](https://github.com/leanprover/cslib) is the Lean library for
  computer science, meant to be for computer science what Mathlib is for
  mathematics. [`library/CSLibExt/`](library/CSLibExt/README.md) extends it.
- [Physlib](https://github.com/leanprover-community/physlib), formerly
  PhysLean, is a community library of physics results in Lean.
  [`library/PhyslibExt/`](library/PhyslibExt/README.md) extends it and follows its conventions.
- [Tau Ceti](https://taucetiproject.org/) is a Lean library of mathematics
  built on Mathlib, written and reviewed by AI agents along human-written
  roadmaps. ATLAS takes first the areas where Tau Ceti has few roadmaps, so
  that the two complement each other ([which areas come
  first](docs/contributing/picking-work.md#which-areas-come-first)).
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
  collects Lean statements of conjectures. ATLAS holds open problems as
  targets on its graph, among the results they rest on.
- [leanblueprint](https://github.com/PatrickMassot/leanblueprint) builds the
  blueprint of one Lean project, with its dependency graph. ATLAS keeps a
  single graph for all its areas, in Autoform's blueprint format.
- The [Archive of Formal Proofs](https://isa-afp.org/) is a refereed
  collection of Isabelle developments, organized like a journal. ATLAS
  joins its own results into one graph instead of separate entries.

## Licensing

ATLAS is licensed under the [Apache License 2.0](LICENSE). The license file
opens with a notice that the codebase is not intended for use to train,
fine-tune, distill, evaluate or otherwise develop ML models. The files of the
earlier ATLAS v1 library are kept at
[revision 1b84f128](https://github.com/facebookresearch/atlas-lean/tree/1b84f12818c30c05a8719a272515a6495332b925/v1).
The `v1/` paths that docstrings cite refer to that revision.
