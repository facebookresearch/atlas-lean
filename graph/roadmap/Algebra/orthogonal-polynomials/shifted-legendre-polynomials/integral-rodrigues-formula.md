# Rodrigues’ formula without factorial denominators

Let $L_n\in\mathbb Z[X]$ be the shifted Legendre polynomial indexed by $n\ge 0$, with constant coefficient $1$ as in the [Shifted Legendre polynomials](../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md) definition. For the formal derivative $D$ on $\mathbb Z[X]$,

$$n!\,L_n(X)=D^{n}\!\bigl(X^n(1-X)^n\bigr).$$

Here $D^n$ means $n$ iterations of $D$, not the $n$th power of a derivative. The factorial multiplies the polynomial; the identity does not require dividing in $\mathbb Z[X]$. For $n=0$, the zeroth iterate is the identity map.

## Sources

- T. H. Koornwinder, [*Orthogonal polynomials, a short introduction*](https://arxiv.org/pdf/1303.2825v2), arXiv:1303.2825v2 (11 November 2021), §4.1, p. 8, for the classical Rodrigues formula in the unshifted Jacobi variable and the identification of Legendre polynomials at parameters zero. The denominator-free identity in the shifted integer variable is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.factorial_mul_shiftedLegendre_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ShiftedLegendre.lean#L46 "Polynomial.factorial_mul_shiftedLegendre_eq").
