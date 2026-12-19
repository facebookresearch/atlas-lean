# Spatial implementation of continuous star isomorphisms

Let $V,W$ be Hilbert spaces over a real- or complex-like field $K$. Any continuous $K$-linear star algebra isomorphism from the bounded endomorphisms of $V$ to those of $W$ is conjugation by some surjective $K$-linear isometry $U:V→W$: it sends $T$ to $UTU^{-1}$. Here $T:V\to V$ is any bounded $K$-linear operator, $UTU^{-1}$ is composition, and the involutions are operator adjoints.

## Idea

The implementing isometry need not be unique: over the complex numbers, $U$ and $e^{iθ}U$ induce the same conjugation, since the scalar phase cancels against its inverse.

## Statements

- [Conjugation by a linear isometric equivalence](conjugation-by-a-linear-isometric-equivalence.md) (`StarAlgEquiv.eq_linearIsometryEquivConjStarAlgEquiv`)

## In Mathlib

- [The C⋆-algebra structure on the bounded operators of a complex Hilbert space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousLinearMap.lean#L20 "instCStarAlgebraContinuousLinearMapComplexIdOfCompleteSpace") (`Mathlib/Analysis/CStarAlgebra/ContinuousLinearMap`)
