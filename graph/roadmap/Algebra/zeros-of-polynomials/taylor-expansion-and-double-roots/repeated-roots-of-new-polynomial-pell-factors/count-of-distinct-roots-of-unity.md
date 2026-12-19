# Counting the distinct $n$-th roots of unity

Let $R$ be an integral domain, $n$ a natural number and $\zeta\in R$. Assume $\zeta^n=1$ and $n\mid j$ for every natural number $j$ such that $\zeta^j=1$. Let $Z_n$ be the set of distinct solutions of $z^n=1$ in $R$ for $n>0$, with $Z_0=\varnothing$ by convention. Then $\#Z_n=n$.

## Sources

- Mathlib, [`IsPrimitiveRoot.card_nthRootsFinset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L695-L696 "IsPrimitiveRoot.card_nthRootsFinset"). For the conventions in the statement: [`IsPrimitiveRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L63-L65 "IsPrimitiveRoot"), [`Polynomial.mem_nthRootsFinset, Polynomial.nthRootsFinset_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L427-L434 "Polynomial.mem_nthRootsFinset, Polynomial.nthRootsFinset_zero").
