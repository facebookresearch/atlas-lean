# The constant term of a split monic polynomial

Let $R$ be a commutative integral domain. Let $f\in R[X]$ be monic of degree $d$ and split into linear factors over $R$. Write $r_1,\ldots,r_d$ for its roots in $R$, counted with multiplicity. Then

$$
f(0)=(-1)^d\prod_{i=1}^d r_i.
$$

For $d=0$ the polynomial is $1$ and the product is empty, with value $1$.

## Sources

- Mathlib, [`Polynomial.Splits.coeff_zero_eq_prod_roots_of_monic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L416 "Polynomial.Splits.coeff_zero_eq_prod_roots_of_monic").
