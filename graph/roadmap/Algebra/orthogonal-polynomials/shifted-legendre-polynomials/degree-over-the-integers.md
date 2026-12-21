# Exact degree of a shifted Legendre polynomial over the integers

Let $L_n\in\mathbb Z[X]$ be the shifted Legendre polynomial indexed by $n\ge 0$, with constant coefficient $1$ as in the [Shifted Legendre polynomials](../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md) definition. Its ordinary polynomial degree over $\mathbb Z$ is exactly $n$. In particular, at $n=0$ the polynomial is a nonzero constant of degree zero; this statement uses the convention $\deg(0)=-\infty$. The coefficient ring in the degree assertion is $\mathbb Z$, not an arbitrary ring obtained by reducing the coefficients.

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8 (15 September 2026), [§18.3, Table 18.3.1, shifted Legendre row](https://dlmf.nist.gov/18.3#T1), for the classical family and its degree-indexed leading coefficient. [Equation (18.7.10)](https://dlmf.nist.gov/18.7.E10) uses the shift $2x-1$ of the ordinary variable; the pinned degree assertion is for the constant-term-one integer normalization.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.degree_shiftedLegendre](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ShiftedLegendre.lean#L91 "Polynomial.degree_shiftedLegendre").
