# The simplicial-chain bifunctor with arbitrary coefficients

Let C be a preadditive category with coproducts indexed by the universe of simplices. For every coefficient object R∈C and simplicial set K, form an ℕ-indexed chain complex C_*(K;R), with Cn(K;R)=∐σ∈K_n R and boundary on a summand given by Σi(−1)^i ιδiσ. This construction is a bifunctor, covariant in both R and K.

## Proof sketch

Use the exact SSet.chainComplexFunctor: apply the coproduct-constant functor to K, then take its alternating-face complex. The native construction retains arbitrary C and arbitrary coefficient objects; no abelian-category, finite-dimensional or rational specialization replaces its statement.

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Basic.lean), SSet.chainComplexFunctor; SSet.ιChainComplex_d; coefficient and simplex coproduct universal property.
