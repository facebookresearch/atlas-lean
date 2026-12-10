/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Basic.Real.Sign
import Mathlib.Tactic.NormNum

/-!
# Tests for the real sign identities

At `-2`, `0` and `3`, the sign is `-1`, `0` and `1`, and the four identities are checked against
these values. At `0` the square of the sign is `0`, not `1`, so `Real.sign_mul_sign_of_ne_zero`
needs `r ≠ 0`.
-/

namespace MathlibExtTest.Basic.Real.Sign

example : Real.sign (-2) * |(-2 : ℝ)| = -2 := Real.sign_mul_abs _

example : Real.sign (-2) = -1 ∧ Real.sign 0 = 0 ∧ Real.sign 3 = 1 :=
  ⟨Real.sign_of_neg (by norm_num), Real.sign_zero, Real.sign_of_pos (by norm_num)⟩

example : Real.sign (-2) * (-2 : ℝ) = 2 := by
  rw [Real.sign_mul_self_eq_abs]
  norm_num

example : (3 : ℝ) / |(3 : ℝ)| = 1 := by
  rw [Real.div_abs_eq_sign, Real.sign_of_pos (by norm_num)]

example : (0 : ℝ) / |(0 : ℝ)| = Real.sign 0 := Real.div_abs_eq_sign 0

example : Real.sign (-2) * Real.sign (-2) = 1 := Real.sign_mul_sign_of_ne_zero (by norm_num)

/-- Without `r ≠ 0` the square of the sign can be `0`. -/
example : Real.sign 0 * Real.sign 0 = 0 := by
  rw [Real.sign_zero, mul_zero]

end MathlibExtTest.Basic.Real.Sign
