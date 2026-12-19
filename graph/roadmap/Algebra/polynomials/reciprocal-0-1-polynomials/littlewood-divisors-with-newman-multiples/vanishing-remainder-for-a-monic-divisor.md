# Vanishing remainder for a monic divisor

Let $R$ be a ring with identity, not necessarily commutative, and let $P,Q\in R[X]$ with $P$ monic. Let $r$ be the remainder of $Q$ on division by $P$, using the order $Q=PH+r$ with $H\in R[X]$ and $\deg r<\deg P$ when $r\ne0$. Then

$$
r=0\quad\Longleftrightarrow\quad P\mid Q.
$$

Divisibility here means $Q=PH$ for some $H\in R[X]$.

## Sources

- Mathlib: [Polynomial.modByMonic_eq_zero_iff_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L404 "Polynomial.modByMonic_eq_zero_iff_dvd").
