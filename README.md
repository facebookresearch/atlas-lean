<p align="center">
  <img src="assets/logo.svg" alt="ATLAS logo" width="720" />
</p>

<h1 align="center">ATLAS</h1>

<p align="center">
  <a href="https://github.com/facebookresearch/atlas-lean/actions/workflows/ci.yml"><img src="https://github.com/facebookresearch/atlas-lean/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI status" /></a>
  <a href="https://github.com/leanprover/lean4/releases/tag/v4.36.0"><img src="https://img.shields.io/badge/Lean-v4.36.0-blue" alt="Lean v4.36.0" /></a>
</p>

> [!NOTE]
> Explore the interactive graph at
> [facebookresearch.github.io/atlas-lean](https://facebookresearch.github.io/atlas-lean/).

## Vision

ATLAS is building a map of mathematics and of the sciences that rest on it,
checked by a computer. The map runs from the foundations to the research
frontier. Every result on it is stated in Lean, linked to the sources it comes
from, and placed among the results it depends on and the ones that use it.

- **One connected map.** Results are nodes of a single dependency graph, not
  separate files. It reaches from Mathlib through mathematics, computer
  science and physics to models in biology, economics, chemistry and other
  fields. A reader can start anywhere and follow the prerequisites down or the
  consequences up.
- **Checked and faithful.** Lean checks every proof. People check what Lean
  cannot: that each statement says what its source says. Every page cites its
  source, and the prerequisites of each Lean result come from compiled Lean.
- **The frontier in view.** The map also shows what is not yet proved:
  established results that still need a Lean proof, and open problems, held as
  targets for anyone to take.
- **Built by people and AI together.** People and AI agents work side by side, through the same pull requests, reviews and merge queue.
  [AutoformBot](https://github.com/facebookresearch/autoform-bot), an
  autoformalization pipeline for developing Lean libraries at scale, does much
  of the writing; [how ATLAS scales](docs/scaling.md) describes what that takes.
- **Made to be used.** The results are reusable building blocks for human- and
  machine-assisted theorem proving, and the map doubles as a set of
  [reading routes and courses](docs/README.md#records-and-guides) for learners.

## Explore

The [website](https://facebookresearch.github.io/atlas-lean/) presents the
libraries as a mathematical reading tree and an interactive dependency graph,
with statements, links to the Lean source, and prerequisites derived from
compiled Lean. Its sources live in [`blueprint/`](blueprint/README.md);
[building and maintaining the explorer](docs/BLUEPRINT.md) covers the local
build and the rules for the graph.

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

Repository checks live in [`scripts/`](scripts/README.md). Run the complete
root validation with:

```bash
scripts/check.sh
```

The remaining `Atlas/` developments are not part of the root build. Their
destinations are tracked in
[#5408](https://github.com/facebookresearch/atlas-lean/issues/5408) and the
[remaining-Atlas record](docs/provenance/remaining-atlas.md); developments
already moved have their records in [`docs/provenance/`](docs/provenance/).

## Contributing

Writing Lean is only one way to help: you can also check a page against its
source, review an area, or propose a target.
[CONTRIBUTING.md](CONTRIBUTING.md) explains how, and
[REVIEWING.md](REVIEWING.md) says what a review checks.

## Licensing

ATLAS is licensed under the [Apache License 2.0](LICENSE). Files inside the
archived `v1/` directory remain subject to their
[original license](v1/LICENSE) and are not relicensed by the root license.
