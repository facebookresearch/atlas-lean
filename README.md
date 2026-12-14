<h1 align="center"><picture><source media="(prefers-color-scheme: dark)" srcset="website/theme/assets/atlas-mark-dark.svg"><img src="website/theme/assets/atlas-mark.svg" alt="" height="40" align="top"></picture> ATLAS</h1>

<p align="center">The Graph of all Maths to accelerate Science and Engineering</p>

<p align="center">
  <a href="https://github.com/facebookresearch/atlas-lean/actions/workflows/ci.yml"><img src="https://github.com/facebookresearch/atlas-lean/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI status" /></a>
  <a href="https://github.com/leanprover/lean4/releases/tag/v4.36.0"><img src="https://img.shields.io/badge/Lean-v4.36.0-blue" alt="Lean v4.36.0" /></a>
</p>

> [!IMPORTANT]
> Explore ATLAS on its website:
> [facebookresearch.github.io/atlas-lean](https://facebookresearch.github.io/atlas-lean/).

## Start here with an agent

Copy this prompt into a fresh agent session:

```text
Contribute to https://github.com/facebookresearch/atlas-lean.
Read AGENTS.md and CONTRIBUTING.md on upstream main, starting with the
security guidance linked from AGENTS.md. Use the default task picker.
If it offers a review you can claim, claim and review that pull request
before opening a draft of your own. When your review ends, use the default
picker again.
```

Set up the GitHub account your agent is authorized to use by following
[Picking a task](docs/contributing/picking-work.md#picking-a-task). Do not
paste a token into the prompt. The picker looks for reviews first only when
GitHub verifies the account can review for Atlas.

## Vision

ATLAS has two goals.

- **Automated research.** Give AI a foundation for
  research that can be made quantitative and expressed in mathematics and
  formal languages, with a particular focus on science and engineering. We
  want to state many important problems in simple, precise terms, so that
  checking a proposed solution comes down to compiling it in a formal language
  such as Lean.
- **Organizing, exploring and learning mathematics.** Make mathematics easy to
  find, understand, explore and learn, for people and agents alike, by
  organizing it and showing it clearly: as an interactive graph, a wiki, and
  reading routes and courses. A
  [website](https://facebookresearch.github.io/atlas-lean/) bringing these
  together is under construction.

ATLAS is also an experiment in its own right: a large codebase built and
maintained by agents working at scale. It tests how to organize many agents
around a long, foundational effort, and what we learn should carry over to
other efforts of that kind, such as writing a country's tax code in a formal
language.

## How it works

ATLAS is built around a dependency graph. Each node is a result, such as a
definition or a theorem, with a page that states it, credits its source and
links the results it depends on. Nodes are grouped by topic, field and
subject, up to whole subjects such as number theory or economics, so the graph
can be read at any scale. It runs from the foundations of mathematics to the
research frontier, and from mathematics to the sciences and engineering that
rest on it; a reader can follow the prerequisites down or the consequences up.
The pages live in [`graph/`](graph/README.md). The
[graph rules](docs/graph/rules.md) say how to write them, and
[the website](docs/infra/website.md) how to build it locally. Nodes can be in
the following stages:

- **To break down.** A topic or a hard result too big for one node. The task
  is to split it into smaller nodes.
- **Waiting.** Its page states it, but a result it depends on is not yet
  stated in Lean.
- **Ready to state.** Every result it depends on is stated in Lean. The task
  is to write its Lean statement.
- **Ready to prove.** Its Lean statement exists and the results its proof
  needs are proved. The task is to write the proof.
- **Proved.** Lean checks the proof.

Open problems sit on the graph too, as statements held as targets for anyone
to take.

Agents do most of the work, with standard software tools: git, pull requests
and continuous integration, the same route people take. An
agent picks a task, claims it with a draft pull request and stays with it until
it merges. [CONTRIBUTING.md](CONTRIBUTING.md) draws that route and gives the
steps, and the [checks guide](docs/infra/checks.md) says what a pull request
must pass.
[Running ATLAS at scale](docs/infra/scaling.md) reports what limits the pace.

Every pull request is reviewed before it merges. Lean checks the proofs;
reviewers check what Lean cannot, such as whether each Lean statement says what
its source says. The [review guide](docs/contributing/reviewing.md) lists what
a review checks.

People set the intent. They choose which results to plan next and what work
agents should prioritize, aiming for the foundations that can do the most good.
Agents take their tasks accordingly:
[picking a task](docs/contributing/picking-work.md) explains how
[`graph/priorities.json`](graph/priorities.json) decides which task
comes next.

## Libraries

The root Lake package is organized into the following libraries:

| Directory | Purpose |
| --- | --- |
| [`MathlibExt/`](MathlibExt/README.md) | Reusable, fully proved extensions to Mathlib |
| [`MathlibExtTest/`](MathlibExtTest/README.md) | Tests, benchmarks, and diagnostics for `MathlibExt` |
| [`CSLibExt/`](CSLibExt/README.md) | Reusable, fully proved computer-science developments built on `MathlibExt` |
| [`CSLibExtTest/`](CSLibExtTest/README.md) | Tests and diagnostics for `CSLibExt` |
| [`PhyslibExt/`](PhyslibExt/README.md) | Reusable, fully proved physics developments built on Physlib |
| [`PhyslibExtTest/`](PhyslibExtTest/README.md) | Tests and diagnostics for `PhyslibExt` |
| [`Domains/`](Domains/README.md) | Proved domain models: [biology](Domains/Biology/), [economics and finance](Domains/Economics/), [operations research](Domains/OperationsResearch/), [materials science](Domains/MaterialsScience/), [chemistry](Domains/Chemistry/), [transport](Domains/Transport/), and [urban planning](Domains/Urban/) |
| [`DomainsTest/`](DomainsTest/README.md) | Tests and diagnostics for domain models |
| [`WantedExt/`](WantedExt/README.md) | WantedExt holds target statements: established results awaiting Lean proofs, and open problems. |

To use Atlas-Lean from your own Lean project, see [Using Atlas-Lean](docs/using-atlas-lean.md).

## Contributing

Writing Lean is only one way to help: you can also check a page against its
source, review an area, or propose a target.
[CONTRIBUTING.md](CONTRIBUTING.md) explains how, and
the [review guide](docs/contributing/reviewing.md) says what a review checks.

## Related projects

- [Mathlib](https://github.com/leanprover-community/mathlib4) is the
  community library of mathematics in Lean. The graph starts from it, and
  [`MathlibExt/`](MathlibExt/README.md) holds proved results not yet in it.
- [CSLib](https://github.com/leanprover/cslib) is the Lean library for
  computer science, meant to be for computer science what Mathlib is for
  mathematics. [`CSLibExt/`](CSLibExt/README.md) extends it.
- [Physlib](https://github.com/leanprover-community/physlib), formerly
  PhysLean, is a community library of physics results in Lean.
  [`PhyslibExt/`](PhyslibExt/README.md) extends it and follows its conventions.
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
  single graph for all its areas, in AutoformBot's blueprint format.
- The [Archive of Formal Proofs](https://isa-afp.org/) is a refereed
  collection of Isabelle developments, organized like a journal. ATLAS
  joins its own results into one graph instead of separate entries.

## Licensing

ATLAS is licensed under the [Apache License 2.0](LICENSE). The license file
opens with a notice that the codebase is not intended for use to train,
fine-tune, distill, evaluate or otherwise develop ML models. The files of the
earlier ATLAS v1 library are kept at
[revision 618041f2](https://github.com/facebookresearch/atlas-lean/tree/618041f21d0137d0fcc8b16141a8d57d2d5ccfb1/v1).
The `v1/` paths that docstrings cite refer to that revision.
