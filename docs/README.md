# Documentation

Notes on how ATLAS runs and how its tools work.
[CONTRIBUTING.md](../CONTRIBUTING.md), at the root of the repository, and the
[review guide](contributing/reviewing.md) hold the rules; these notes explain
them and go into detail.

## How the project runs

- [how-atlas-works.md](how-atlas-works.md): the life of a pull request, from
  pick to merge, in one diagram.
- [contributing/](contributing/): one guide per step of the
  [typical workflow](../CONTRIBUTING.md#a-typical-workflow):
  [picking work](contributing/picking-work.md),
  [working on a pull request](contributing/working.md) with its
  [Lean and graph details](contributing/graph-in-pull-requests.md),
  [public references](contributing/public-references.md) and
  [code style](contributing/code-style.md), and the
  [review guide](contributing/reviewing.md): what a review checks.
- [infra/](infra/): how the project's infrastructure runs:
  [checks](infra/checks.md), [merging](infra/merging.md), the
  [website](infra/website.md), [version bumps](infra/version-bumps.md) and
  [running ATLAS at scale](infra/scaling.md).
- [glossary.md](glossary.md): the words used in this repository, in plain
  terms.

## The graph

- [graph/](graph/): the [graph rules](graph/rules.md) for writing, placing
  and expanding pages; [maintaining the graph](graph/maintaining.md), with
  graph-sync batches and credited pages; [cards](graph/cards.md), the graph's
  reading level; and the website's [Mathlib pages](graph/mathlib-pages.md).
- [mathlib-layer.md](mathlib-layer.md): the Mathlib layer of the dependency
  graph.
- [mathgraph-import.md](mathgraph-import.md): importing pages from mathgraph.

## Library notes

- [complexity-framework.md](complexity-framework.md): the canonical complexity
  framework.
- [logics.md](logics.md): program logics and verification conditions.
- [specifications.md](specifications.md): relational specifications.
- [synthetic-geometry-foundations.md](synthetic-geometry-foundations.md):
  mates, Beck–Chevalley, slice pullbacks and generalized elements.
- [synthetic-geometry-modal-foundations.md](synthetic-geometry-modal-foundations.md):
  cohesive adjoint strings, modal absorption and pushout/pullback adjunctions.
