# Normalized simplicial chains with arbitrary coefficients

Let $K$ be a simplicial set, $C$ a preadditive category with coproducts indexed by types in the simplex universe, and $R$ an object of $C$. The normalized chain complex N*(K;R) has degree-n object the coproduct of copies of R indexed by nondegenerate n-simplices. Its differential is the alternating face sum with degenerate faces contributing zero.

## Proof sketch

The simplicial splitting gives the coproduct presentation on nondegenerate simplices. The differential on a generator is the alternating sum of its faces, with a degenerate face contributing zero.

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Nondegenerate.lean), SSet.normalizedChainComplex, ιNormalizedChainComplex_d, ιNormalizedChainComplex_eq_zero and isColimitCofanNormalizedChainComplex.
