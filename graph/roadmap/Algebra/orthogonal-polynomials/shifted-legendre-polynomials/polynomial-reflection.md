# Reflection of a shifted Legendre polynomial

Let $L_n\in\mathbb Z[X]$ be the shifted Legendre polynomial indexed by $n\ge 0$, with constant coefficient $1$ as in the [Shifted Legendre polynomials](../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md) definition. Substitution of $1-X$ for $X$ gives the following equality in $\mathbb Z[X]$:

$$(-1)^n L_n(1-X)=L_n(X).$$

Thus reflection preserves the polynomial when $n$ is even and negates it when $n$ is odd. Here $L_n(1-X)$ denotes polynomial composition, not evaluation at a particular number.

## Sources

- T. H. Koornwinder, [*Orthogonal polynomials, a short introduction*](https://arxiv.org/pdf/1303.2825v2), arXiv:1303.2825v2 (11 November 2021), §4.1, p. 7, immediately after (4.2), for reflection in the unshifted Jacobi variable with interchange of the two parameters; p. 8 identifies the zero-parameter case as Legendre. The displayed integral polynomial composition in the shifted variable is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ShiftedLegendre.lean#L102 "Polynomial.neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq").
