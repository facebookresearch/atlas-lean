# Open covers of schemes

An open cover of a scheme $X$ is a family $(u_i:U_i→X)_{i∈I}$, indexed by a set $I$, in which each $u_i$ identifies its source with an open subscheme of $X$ and every point of $X$ lies in at least one of these images.

## Idea

The members need not literally be subsets of $X$: an open immersion identifies its source with its image. This lets a cover remember the schemes and maps used as charts.

## Statements

- [Open covers of schemes](statement.md) — `AlgebraicGeometry.Scheme.OpenCover`.

## In Mathlib

- [Transition maps between covering charts and common refinements at overlap points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Cover/Directed.lean#L42 "AlgebraicGeometry.Scheme.Cover.LocallyDirected")
- [Covering families of schemes for a specified precoverage](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Cover/MorphismProperty.lean#L48 "AlgebraicGeometry.Scheme.Cover")
- [When covering charts and their maps respect a fixed base scheme](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Cover/Over.lean#L44 "AlgebraicGeometry.Scheme.Cover.Over")
- [For a morphism property $P$ that is Zariski-local on the source, a $P$-cover indexed in a universe no larger than that of the schemes gives a one-member $P$-cover from the coproduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Cover/Sigma.lean#L33 "AlgebraicGeometry.Scheme.Cover.sigma")
