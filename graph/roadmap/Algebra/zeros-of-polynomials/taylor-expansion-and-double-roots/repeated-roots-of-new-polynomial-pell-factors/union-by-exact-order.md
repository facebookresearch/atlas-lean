# Roots of unity grouped by exact order

Let $R$ be an integral domain with decidable equality, and let $n$ be a natural number. For $k>0$, let $Z_k$ be the set of solutions of $z^k=1$ in $R$ and $P_k$ the set of elements of multiplicative order $k$. Write $D_k$ for the positive divisors of $k$. At zero use the convention $Z_0=P_0=D_0=\varnothing$. Then

$$
Z_n=\bigcup_{k\in D_n}P_k.
$$

## Sources

- Mathlib, [`IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L775-L776 "IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots"). For the conventions in the statement: [`IsPrimitiveRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L63-L65 "IsPrimitiveRoot"), [`mem_primitiveRoots, primitiveRoots_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L87-L95 "mem_primitiveRoots, primitiveRoots_zero"), [`Polynomial.mem_nthRootsFinset, Polynomial.nthRootsFinset_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L427-L434 "Polynomial.mem_nthRootsFinset, Polynomial.nthRootsFinset_zero"), [`Nat.mem_divisors`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Divisors.lean#L109-L111 "Nat.mem_divisors"), [`Nat.divisors_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Divisors.lean#L244-L246 "Nat.divisors_zero").
