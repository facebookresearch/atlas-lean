# Degree bound for a constant times a power of the variable

Let $R$ be a semiring with identity and let $C:R\to R[X]$ send each coefficient to the constant polynomial with that value. For every $a\in R$ and every $k\in\mathbb N$,

$$
\deg(C(a)X^k)\le k,
$$

with $\deg 0=-\infty$.

## Sources

- Mathlib, [`Polynomial.degree_C_mul_X_pow_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L205-L207).
