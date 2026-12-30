# Roots of a product of distinct monic linear factors

Let $R$ be an integral domain and $S$ a finite subset of $R$. The multiset of roots in $R$ of the polynomial

$$\prod_{a\in S}(X-a)\in R[X]$$

contains each element of $S$ once and no other elements. For $S=\varnothing$ the product is $1$ and the multiset is empty.

## Sources

- Mathlib, [`Polynomial.roots_prod_X_sub_C`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L326 "Polynomial.roots_prod_X_sub_C").
