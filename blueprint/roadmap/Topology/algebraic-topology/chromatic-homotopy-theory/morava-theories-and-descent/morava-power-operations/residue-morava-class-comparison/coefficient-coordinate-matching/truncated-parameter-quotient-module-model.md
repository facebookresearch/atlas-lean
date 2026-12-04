# The module of a truncated formal-parameter quotient

Let A be a commutative ring, \(S=A[[t_1,\ldots,t_m]]\), choose \(0\le j\le m\), and choose positive integers \(a_1,\ldots,a_j\). As an A-module, \(S/(t_1^{a_1},\ldots,t_j^{a_j})\) is naturally isomorphic to the finite product of \(A[[t_{j+1},\ldots,t_m]]\) indexed by \(0\le e_i<a_i\). The component indexed by e keeps the corresponding first-j exponents. This is a module model; multiplication mixes truncated exponents, so no product-algebra equivalence is asserted.

## Proof sketch

Retain exactly the coefficients whose first-j exponents satisfy the bounds, and group them by that finite exponent tuple. Extension by zero gives surjectivity onto the product of the remaining formal-series modules. A series is in the kernel precisely when its coefficients on all allowed tuples vanish. Assign each forbidden monomial to the first index i with exponent≥a_i, remove a_i copies of t_i, and use the remaining coefficients to form g_i. Then f=Σ_i t_i^(a_i)g_i. This is a finite ideal expression because j is finite. Conversely, every such multiple has no allowed coefficient. Thus the kernel is exactly the displayed ideal. All maps are coefficientwise A-linear and use the actual finite multi-index carrier.

## Depends on

- [ideal](../../../../../../../RingTheory/commutative-rings/ideal.md)
- [multivariable power series](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/multivariable-power-series.md)
- [commutative ring structure on multivariable series](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/commutative-ring-structure-on-multivariable-series.md)

## Proof depends on

- [variable power divisibility coefficient criterion](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/variable-power-divisibility-coefficient-criterion.md)

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean), coeff_mul/coeff_X_pow and the complete coefficient-shift proof of X_pow_dvd_iff, lines218–220,414–416 and604–658. The multi-variable quotient model is the explicit finite coefficient decomposition here.
