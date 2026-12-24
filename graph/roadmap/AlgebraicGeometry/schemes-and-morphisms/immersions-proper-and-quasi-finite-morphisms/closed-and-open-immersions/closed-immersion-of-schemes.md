# Closed immersion of schemes

A morphism of schemes $i:X\to P$ is a **closed immersion** if it satisfies both of the following conditions:

1. The map on underlying topological spaces identifies $X$ homeomorphically with a closed subset of $P$, equipped with the subspace topology.
2. For every point $x\in X$, the induced homomorphism of local rings $\mathcal{O}_{P,i(x)}\to\mathcal{O}_{X,x}$ is surjective.

## Sources

- Mathlib, [`AlgebraicGeometry.IsClosedImmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean#L37-L43), with the [closed embedding condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Induced.lean#L146-L163) and [surjectivity on stalks](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/SurjectiveOnStalks.lean#L32-L38).
