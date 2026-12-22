# Remainder at a linear divisor

Let $A$ be a commutative ring with identity, $a\in A$, and $f\in A[X]$. The remainder from monic division by $X-a$ is the constant polynomial with value $f(a)$:

$$
f\bmod (X-a)=f(a).
$$

Here the right side is viewed as an element of $A[X]$.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), Version 2, 2008, §7.2.3, Theorem 7.12 and its proof, p. 180, identifying the constant remainder.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [the author’s chapter on polynomials](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/poly.xml), revision a2ee960cb1dd024b791bb745289beab69316e22f, proof of the corollary with identifier `poly-corollary-factor`, for field coefficients.
- Mathlib: [remainder modulo a monic linear polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L605 "Polynomial.modByMonic_X_sub_C_eq_C_eval").
