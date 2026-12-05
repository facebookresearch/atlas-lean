# Smooth radial bumps in Euclidean space

For c∈R^d and 0<r_in<r_out, there is a smooth real function b with 0≤b≤1, b=1 on the closed inner ball, and {x:b(x)≠0} equal to the open outer ball. Its topological support, the closure of that nonzero set, is contained in the closed outer ball and is compact.

## Proof sketch

Use an inner-product bump built from a smooth transition and the norm, constant near the center. Translation and rescaling give the prescribed radii; Euclidean closed balls are compact.

## Depends on

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/InnerProduct.lean), ContDiffBumpBase.ofInnerProductSpace and hasContDiffBump_of_innerProductSpace, lines35–61.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/Basic.lean), ContDiffBump, its smoothness, plateau, support and compact-support lemmas.
