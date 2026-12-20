# Scheme covers defined by a morphism property

Fix a property $P$ of scheme maps, a scheme $S$, and a family $(f_i:X_i→S)_{i∈I}$ indexed by a set $I$. The presieve consisting of the arrows in this family belongs to the precoverage defined by $P$ precisely when each $f_i$ has $P$ and every point of $S$ lies in the image of some $f_i$.

## Idea

Two tests have different roles: the individual maps must have the specified property, and their images collectively have to reach the whole base. Neither condition alone describes a covering family.

## Statements

- [The covering-family criterion](the-covering-family-criterion.md) — `AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff`.

## In Mathlib

- [Cover-density of affine $P$-schemes among $P$-schemes over $S$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Sites/Affine.lean#L52 "AlgebraicGeometry.Scheme.isCoverDense_toOver_Spec") — Here $P$ contains identities, is stable under composition and base change, and is Zariski-local on the source. It also satisfies cancellation: if $g$ and $g∘f$ have $P$, so does $f$.
- [The pretopology for a property containing identities and stable under composition and base change](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Sites/Pretopology.lean#L39 "AlgebraicGeometry.Scheme.pretopology")
- [Restricting the topology defined by $P$ to schemes over $S$ whose structure maps have property $Q$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Sites/Small.lean#L135 "AlgebraicGeometry.Scheme.smallGrothendieckTopology")
