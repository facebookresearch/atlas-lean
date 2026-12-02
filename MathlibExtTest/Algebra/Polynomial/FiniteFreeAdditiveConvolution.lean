/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace Polynomial

-- For two monic quadratics, the cross term in the constant coefficient has weight 1/2.
example :
    finiteFreeAdditiveConvolution 2 (X ^ 2 + C (2 : ℚ) * X + C 3)
      (X ^ 2 + C 4 * X + C 7) = X ^ 2 + C 6 * X + C 14 := by
  norm_num [finiteFreeAdditiveConvolution, Finset.sum_range_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Nat.factorial_succ,
    coeff_X_pow, coeff_add, coeff_C_mul, coeff_C, coeff_X, ← C_add]
  rw [← C_mul, ← C_mul, ← C_add, ← C_add]
  norm_num

-- Lower-degree inputs still use the supplied d, and the d=0 case multiplies constants.
example : finiteFreeAdditiveConvolution 2 (X : Polynomial ℚ) X = C (1 / 2) := by
  norm_num [finiteFreeAdditiveConvolution, Finset.sum_range_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Nat.factorial_succ, coeff_X]

example : finiteFreeAdditiveConvolution 0 (C (-2 : ℚ)) (C 3) = C (-6) := by
  norm_num [finiteFreeAdditiveConvolution, Finset.sum_range_succ,
    Finset.Nat.antidiagonal_zero, coeff_C]

end Polynomial
