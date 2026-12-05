# The relative simplicial-chain bifunctor

For a monomorphism L→K of simplicial sets and arbitrary coefficient object R in a preadditive category C with the requisite coproducts, C_*(K,L;R) is the cokernel of C*(L;R)→C_*(K;R). It is bifunctorial in R and the monomorphism datum.

## Proof sketch

Reuse SSetPair.chainComplexFunctor, defined as the cokernel of the left-to-right natural transformation. Degreewise coproducts split over simplices in L and their complement, supplying the native monomorphism and cokernel. Retain its whole generic source type; abelian hypotheses enter only the homology statements.

## Depends on

- [The simplicial-chain bifunctor with arbitrary coefficients](simplicial-chain-complex-functor.md)

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Relative.lean), SSetPair.chainComplexFunctor, chainComplexFunctorπ, native degreewise monomorphism/cokernel and shortComplex.
