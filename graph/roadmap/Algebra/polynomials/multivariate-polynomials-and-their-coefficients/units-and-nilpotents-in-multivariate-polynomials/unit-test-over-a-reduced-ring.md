# Testing polynomial units over a reduced ring by total degree

Suppose $R$ is a reduced commutative ring with identity and $f\in R[X_i\mid i\in I]$ for an arbitrary set $I$. Let $c_0$ be the constant coefficient of $f$. Then $f$ is invertible precisely when $c_0$ is invertible in $R$ **and** $f$ has total degree zero, taking the total degree of zero to be zero.

## Related results

- [Recognizing constant polynomials by total degree zero](total-degree-zero.md)
- [Invertibility of a polynomial from its constant and nonconstant coefficients](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/unit-test-by-coefficients.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (3.22), p. 14, for the definition of a reduced ring. The finite-variable unit criterion is posed as an exercise in (3.37), p. 15, with solution (2′), p. 172. The total-degree formulation is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.isUnit_iff_totalDegree_of_isReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L82 "MvPolynomial.isUnit_iff_totalDegree_of_isReduced").
