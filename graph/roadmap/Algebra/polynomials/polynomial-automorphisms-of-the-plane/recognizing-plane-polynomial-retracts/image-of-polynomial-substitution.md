# Image of a multivariate polynomial substitution

Let $R$ and $S$ be commutative semirings with identity, with $S$ an $R$-algebra. For any set $I$ and family $a:I\to S$, let $\operatorname{ev}_a:R[X_i\mid i\in I]\to S$ be evaluation at $a$ using the structure map on coefficients. Then

$$
R[\{a(i)\mid i\in I\}]=\operatorname{im}(\operatorname{ev}_a).
$$

The left side is the smallest $R$-subalgebra of $S$ containing every $a(i)$.

For $I=\varnothing$, the image is the image of the structure map $R\to S$, not necessarily all of $S$.

## Sources

- Mathlib: [Algebra.adjoin_range_eq_range_aeval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L710 "Algebra.adjoin_range_eq_range_aeval").
