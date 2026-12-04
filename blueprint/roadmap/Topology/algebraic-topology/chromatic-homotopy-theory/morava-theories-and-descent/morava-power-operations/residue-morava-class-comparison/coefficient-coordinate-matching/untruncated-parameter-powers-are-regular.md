# An untruncated variable power is regular on the quotient

In the previous model, with j<m and a positive integer b, multiplication by \(t_{j+1}^{b}\) on \(S/(t_1^{a_1},\ldots,t_j^{a_j})\) is injective. A may have zero divisors. The same assertion holds after an arbitrary principal coefficient quotient of A.

## Proof sketch

The finite coefficient-product model makes the action of t_(j+1)^b a coefficient shift in one of the remaining variables, on each factor. A shift by b is injective on the series coefficient function even when A has zero divisors: the coefficient at exponent q+b recovers the original coefficient at q. It therefore acts injectively on every factor and on their finite product. Replacing A by a coefficient quotient changes the coefficient values but not this shift calculation.

## Depends on

- [truncated parameter quotient module model](truncated-parameter-quotient-module-model.md)
- [multivariable series variable](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/multivariable-series-variable.md)

## Proof depends on

- [variable power divisibility coefficient criterion](../../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/variable-power-divisibility-coefficient-criterion.md)
- [formal series principal coefficient quotient](formal-series-principal-coefficient-quotient.md)

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean), coeff_mul/coeff_X_pow and the complete coefficient-shift proof of X_pow_dvd_iff, lines218–220,414–416 and604–658. The multi-variable quotient model is the explicit finite coefficient decomposition here.
