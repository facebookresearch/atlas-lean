# Rayleigh difference of a polynomial

Let $n\ge1$, let $f\in\mathbb C[z_1,\ldots,z_n]$ and write $\partial_i$ for the formal partial derivative in $z_i$. For $1\le i,j\le n$, the **Rayleigh difference** of $f$ at the two indices is the polynomial

$$
\Delta_{ij}(f)=(\partial_i f)(\partial_j f)-f\,\partial_i(\partial_j f).
$$

The indices may coincide. The same formula in $\mathbb R[z_1,\ldots,z_n]$ defines the Rayleigh difference for a real polynomial.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- Formal partial differentiation of multivariate polynomials.

## Sources

- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://arxiv.org/pdf/math/0605678v4), arXiv:math/0605678v4 (9 May 2007), §5, definition immediately before Theorem 5.6 and its use for real polynomials in that theorem, p. 9. The [arXiv record](https://arxiv.org/abs/math/0605678v4) gives the journal reference *Advances in Mathematics* **216** (2007), no. 1, 302–320.
- Mathlib: [MvPolynomial.pderiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L60 "MvPolynomial.pderiv") for formal partial differentiation.
