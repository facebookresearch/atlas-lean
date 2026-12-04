# A principal coefficient quotient commutes with formal power series

Let A and B be commutative rings, \(f:A\to B\) a surjective ring homomorphism with \(\ker(f)=(a)\), and \(\sigma\) any variable type. The coefficientwise map induces a ring equivalence \(A[[\sigma]]/(C(a))\cong B[[\sigma]]\). It sends the class of each formal variable to the same formal variable. No finite-variable, flatness or Noetherian assumption is required.

## Proof sketch

The actual coefficientwise map is a ring homomorphism. It is surjective by choosing a preimage in A for each coefficient of a series over B. If a series lies in its kernel, every coefficient lies in (a). Choose a coefficientwise witness for that multiple, assemble those witnesses into a series g, and use the full constant-multiplication coefficient formula to identify the original series with g·C(a). Conversely that product is in the kernel because f(a)=0. Hence the kernel is exactly the principal series ideal. The ordinary quotient first-isomorphism equivalence gives the result; coefficientwise mapping sends every variable to itself. This proof uses choice and the actual formal-series carrier/convolution, not a finite-generation assertion about arbitrary coefficient ideals.

## Depends on

- [ideal](../../../../../../../RingTheory/commutative-rings/ideal.md)
- [multivariable power series](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/multivariable-power-series.md)
- [commutative ring structure on multivariable series](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/commutative-ring-structure-on-multivariable-series.md)
- [coefficient homomorphism on multivariable series](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/coefficient-homomorphism-on-multivariable-series.md)

## Proof depends on

- [constant series multiplication coefficient](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/constant-series-multiplication-coefficient.md)

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean), map/coeff_map, lines505–547; coeff_mul_C and coeff_C_mul, lines419–425; the quotient and surjectivity are the explicit coefficientwise derivation given here.
