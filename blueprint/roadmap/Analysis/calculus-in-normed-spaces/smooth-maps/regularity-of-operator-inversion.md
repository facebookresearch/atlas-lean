# Regularity of operator inversion at an isomorphism

Let $E,F$ be normed spaces over a nontrivially normed field $K$, with $E$ complete. Let $e:E\to F$ be a continuous linear equivalence, so its inverse is also continuous. Consider the map from continuous linear operators $E\to F$ to continuous linear operators $F\to E$ that takes the inverse when there is a continuous linear equivalence and is zero otherwise. At the operator underlying $e$, this map is $C^n$ for every supported order $n$ (finite, smooth or analytic). The regularity is at an invertible operator, not across the singular locus. In real finite dimensions this is the regularity of the map sending an invertible matrix to its inverse.

## Sources

- [Mathlib, `contDiffAt_map_inverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L851 "contDiffAt_map_inverse").
