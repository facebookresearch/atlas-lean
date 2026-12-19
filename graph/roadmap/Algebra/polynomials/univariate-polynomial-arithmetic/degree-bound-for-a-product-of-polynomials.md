# Degree bound for a product of polynomials

Let $R$ be a semiring, and give the zero polynomial degree $-\infty$. If $P,Q\in R[X]$ satisfy $\deg P\le a$ and $\deg Q\le b$ for $a,b\in\mathbb N\cup\{-\infty\}$, then

$$
\deg(PQ)\le a+b,
$$

where a sum with $-\infty$ is $-\infty$.

## Sources

- Mathlib, [bounding the product degree from two upper bounds](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L399-L400 "Polynomial.degree_mul_le_of_le").
