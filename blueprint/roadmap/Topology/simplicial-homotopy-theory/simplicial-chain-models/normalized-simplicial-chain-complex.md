# Normalized simplicial chains with arbitrary coefficients

For the same C,R,K, the normalized chain complex N*(K;R) has degree-n object the coproduct of copies of R indexed by nondegenerate n-simplices. Its differential is the alternating face sum with degenerate faces contributing zero.

## Proof sketch

Reuse SSet.normalizedChainComplex and its nondegenerate cofan. The formula follows from the native normalized-generator differential and the native zero equation for degenerate generators.

## Depends on

- [The simplicial-chain bifunctor with arbitrary coefficients](simplicial-chain-complex-functor.md)

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Nondegenerate.lean), SSet.normalizedChainComplex, ιNormalizedChainComplex_d, ιNormalizedChainComplex_eq_zero and isColimitCofanNormalizedChainComplex.
