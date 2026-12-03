# Uniform bounds for unconditional suppression projections

For an unconditional Schauder basis b of a Banach space, $P_A x=sum_{n∈A}f_n(x)e_n$ is a continuous finite-rank projection for every finite A, and there is one C such that ||P_A||≤C for all A.

## Proof sketch

An unconditional expansion is pointwise bounded over every finite partial sum: split an arbitrary finite set into a convergent tail and a subset of one fixed finite set. Banach–Steinhaus then gives the common operator bound.

## Depends on

- [Unconditional Schauder bases](unconditional-schauder-basis.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean), UnconditionalSchauderBasis.exists_norm_proj_le; full proof lines225ff.
