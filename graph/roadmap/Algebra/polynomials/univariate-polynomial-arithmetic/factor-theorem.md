# The factor theorem for a linear polynomial

Given a polynomial $f\in A[X]$ over a commutative ring $A$ with identity and an element $a\in A$, evaluation at $a$ vanishes exactly when $f$ has the linear factor $X-a$:

$$
f(a)=0\quad\Longleftrightarrow\quad \exists q\in A[X],\quad f=(X-a)q.
$$

No nonzero hypothesis on $f$ is needed.

## Remarks

The related [quotient identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L620 "Polynomial.mul_divByMonic_eq_iff_isRoot") uses the particular quotient returned by monic division.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), Version 2, 2008, §7.2.3, Theorem 7.12, p. 180, divisibility criterion.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [the author’s chapter on polynomials](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/poly.xml), revision a2ee960cb1dd024b791bb745289beab69316e22f, corollary `poly-corollary-factor`, for a field.
- Mathlib: [linear-factor divisibility and roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L627 "Polynomial.dvd_iff_isRoot").
