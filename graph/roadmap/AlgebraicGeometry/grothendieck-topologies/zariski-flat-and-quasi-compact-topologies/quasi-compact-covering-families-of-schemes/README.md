# Quasi-compact covering families of schemes

Let $(f_i:X_i→S)_{i∈I}$ be a family of scheme maps. It is quasi-compact as a family when, for every affine open $U$ of $S$, there is a finite subset $J⊆I$ and, for each $j∈J$, a quasi-compact open $V_j⊆X_j$ such that the union of the images $f_j(V_j)$ is exactly $U$. Quasi-compact means that every open cover admits a finite subcover.

## Idea

The entire family need not be finite and its members need not be quasi-compact schemes. The finite test is made separately over each affine open of the base.

## Statements

- [Quasi-compactness of a family](quasi-compactness-of-a-family.md) — `AlgebraicGeometry.QuasiCompactCover`.

## In Mathlib

- [The precoverage from quasi-compact families](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Sites/QuasiCompact.lean#L49 "AlgebraicGeometry.Scheme.qcPrecoverage")
- [Testing the $P$-quasi-compact sheaf condition on Zariski covers and surjective singleton $P$-maps between affine schemes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Sites/SheafQuasiCompact.lean#L100 "AlgebraicGeometry.isSheaf_propQCTopology_iff") — This criterion assumes that $P$ contains identities, is stable under composition and base change, and is Zariski-local on the source.
