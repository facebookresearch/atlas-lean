# The relative simplicial-chain bifunctor

For a monomorphism L→K of simplicial sets and arbitrary coefficient object R in a preadditive category C with the requisite coproducts, C_*(K,L;R) is the cokernel of C*(L;R)→C_*(K;R). It is bifunctorial in R and the monomorphism datum.

## Proof sketch

In each degree the monomorphism identifies the simplices of $L$ with a subset of the simplices of $K$. The corresponding summands give a split inclusion whose cokernel is the coproduct on the complement. The degreewise cokernels form the cokernel complex, with its induced maps.

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Relative.lean), SSetPair.chainComplexFunctor, chainComplexFunctorπ, native degreewise monomorphism/cokernel and shortComplex.
