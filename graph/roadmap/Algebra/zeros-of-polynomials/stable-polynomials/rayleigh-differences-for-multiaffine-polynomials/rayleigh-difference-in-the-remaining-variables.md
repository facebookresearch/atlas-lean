# Rayleigh differences after separating one variable

Let $f\in\mathbb R[z_1,\ldots,z_n]$ be nonzero and multiaffine, so its degree in each variable is at most one. Write $\partial_k$ for formal partial differentiation in $z_k$. Choose distinct $i,j\in\{1,\ldots,n\}$. Put $h=f|_{z_i=0}$ and $g=\partial_i f$.

Then the Rayleigh difference satisfies

$$
\Delta_{ij}(f)=(\partial_i f)(\partial_j f)-f\,\partial_i(\partial_j f)
=g\,\partial_j h-h\,\partial_j g.
$$

In particular, the right-hand side belongs to $\mathbb R[z_k:k\ne i]$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Rayleigh difference of a polynomial](rayleigh-difference.md)

## Proof depends on

- [Constant and linear parts of a multiaffine polynomial in one variable](constant-and-linear-parts-in-one-variable.md)
- The product rule for formal partial derivatives, $\partial_j z_i=0$ for $i\ne j$, and commutation of $\partial_i$ and $\partial_j$.
- The monomial formula for $\partial_j$ on polynomials that do not involve $z_i$.

## Related results

- [Mixed differential operator](../../../polynomials/mixed-partial-derivatives-of-polynomials/mixed-differential.md) uses factors $1-\partial_k$ rather than the individual partial derivatives.
- [The mixed differential ignores the order of the indices](../../../polynomials/mixed-partial-derivatives-of-polynomials/mixed-differential-eq-of-perm.md) concerns compositions of those factors.

## Sources

- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://arxiv.org/pdf/math/0605678v4), arXiv:math/0605678v4 (9 May 2007), §5, the definition before Theorem 5.6, p. 9, and the first displayed calculation in the proof of (2) to (1), p. 10, for distinct indices. The [arXiv record](https://arxiv.org/abs/math/0605678v4) gives the journal reference *Advances in Mathematics* **216** (2007), no. 1, 302–320.
- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://doi.org/10.1016/j.aim.2007.05.011), *Advances in Mathematics* **216** (2007), no. 1, 302–320 (not read; unverified).
- Mathlib: [MvPolynomial.pderiv_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L109 "MvPolynomial.pderiv_mul"), [MvPolynomial.pderiv_X_of_ne](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L99 "MvPolynomial.pderiv_X_of_ne") and [MvPolynomial.pderiv_comm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L135 "MvPolynomial.pderiv_comm") for the differentiation rules, and [MvPolynomial.pderiv_monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L68 "MvPolynomial.pderiv_monomial") for the exponents after differentiation.
