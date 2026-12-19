# Linear factors of $X^n-1$ at roots of unity

Let $R$ be an integral domain and $n$ a positive integer. Suppose $R$ contains an element $\zeta$ of multiplicative order $n$. In $R[X]$,

$$
X^n-1=\prod_{\substack{z\in R\\z^n=1}}(X-z),
$$

where each distinct root occurs once and $z$ denotes a constant polynomial in the product.

## Sources

- Mathlib, [`Polynomial.X_pow_sub_one_eq_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L118-L119 "Polynomial.X_pow_sub_one_eq_prod"). For the conventions in the statement: [`IsPrimitiveRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L63-L65 "IsPrimitiveRoot"), [`Polynomial.mem_nthRootsFinset, Polynomial.nthRootsFinset_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L427-L434 "Polynomial.mem_nthRootsFinset, Polynomial.nthRootsFinset_zero").
