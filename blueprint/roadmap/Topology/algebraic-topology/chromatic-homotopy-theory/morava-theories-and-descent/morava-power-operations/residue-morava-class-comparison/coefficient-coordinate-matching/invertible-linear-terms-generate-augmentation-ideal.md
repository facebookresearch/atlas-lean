# Invertible linear coefficients generate the formal-series augmentation ideal

Let A be a commutative ring and \(S=A[[t_1,\ldots,t_m]]\), where m is a finite nonnegative integer. Let \(f_1,\ldots,f_m\in S\) have zero constant coefficient. If their m×m matrix of linear coefficients is invertible over A, then \((f_1,\ldots,f_m)=(t_1,\ldots,t_m)\) as ideals of S. The statement includes m=0 and requires neither a field nor Noetherianity.

## Proof sketch

Assign each nonconstant monomial to its first variable with positive exponent, and remove one copy of that variable. Applied coefficientwise to each f_i, this constructs series A_ij(t) with \(f_i=\sum_j A_{ij}(t)t_j\). Their constant matrix is exactly the matrix of linear coefficients. Constant coefficient is a ring homomorphism, so the constant coefficient of det(A(t)) is det(A(0)), a unit. The full ring-general power-series unit criterion makes det(A(t)) a unit in S. The finite square-matrix determinant criterion then makes A(t) a unit matrix. The equation f=A(t)t and its inverse t=A(t)^{-1}f prove both ideal inclusions. The finite index set makes each matrix product and determinant a finite sum; the series coefficient construction itself uses the actual finite multi-index carrier.

## Depends on

- [ideal](../../../../../../../RingTheory/commutative-rings/ideal.md)
- [multivariable power series](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/multivariable-power-series.md)
- [commutative ring structure on multivariable series](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/commutative-ring-structure-on-multivariable-series.md)
- [multivariable series variable](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/multivariable-series-variable.md)
- [matrix carrier](../../../../../../../LinearAlgebra/matrix-algebra/general-matrix-constructions/matrix-carrier.md)

## Proof depends on

- [multivariable series constant coefficient homomorphism](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/multivariable-series-constant-coefficient-homomorphism.md)
- [multivariable series unit constant coefficient criterion](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/multivariable-series-unit-constant-coefficient-criterion.md)
- [matrix unit determinant criterion](../../../../../../../LinearAlgebra/matrix-algebra/general-matrix-constructions/matrix-unit-determinant-criterion.md)

## Sources

- C. Rezk, Notes on the Hopkins–Miller theorem, Contemporary Mathematics 220 (1998), 313–366. — [checked source](https://doi.org/10.1090/conm/220/03107), §6.9, Lemma 6.10 and the following invertible-Jacobian argument for formal power-series coordinates, printed pp. 326–327; the ideal-only proof is derived explicitly here.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Inverse.lean), isUnit_iff_constantCoeff, lines 135–140, full Ring/variable-general statement and proof; together with Matrix.isUnit_iff_isUnit_det, NonsingularInverse.lean, lines 124–126.
