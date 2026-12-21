# Constant and linear parts of a multiaffine polynomial in one variable

Let $n\ge 1$ and let $f\in\mathbb R[z_1,\ldots,z_n]$ be a nonzero multiaffine polynomial, meaning that its degree in each variable is at most one. For $1\le i\le n$, let $h$ be the polynomial obtained by setting $z_i=0$ and leaving the other variables unchanged. Let $g=\partial_i f$ be the formal partial derivative in $z_i$.

Both $h$ and $g$ belong to $\mathbb R[z_k:k\ne i]$, and in the original polynomial ring one has

$$
f=h+z_i g.
$$

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- Degree in a single variable, specialization and formal partial differentiation.

## Proof depends on

- The degree bound on every monomial with nonzero coefficient, specialization of a monomial at zero and the partial derivative of a monomial.

## Sources

- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://arxiv.org/pdf/math/0605678v4), arXiv:math/0605678v4 (9 May 2007), p. 1 for multiaffinity and §5, the opening of the proof of Theorem 5.6, implication (2) to (1), p. 10. The [arXiv record](https://arxiv.org/abs/math/0605678v4) gives the journal reference *Advances in Mathematics* **216** (2007), no. 1, 302–320.
- Mathlib: [MvPolynomial.degreeOf_le_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L235 "MvPolynomial.degreeOf_le_iff") for the exponent bound and [MvPolynomial.pderiv_monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L68 "MvPolynomial.pderiv_monomial") for the derivative.
