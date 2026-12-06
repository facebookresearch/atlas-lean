/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ArsinhBounds
import Mathlib.Tactic.NormNum

/-! Tests for the logarithmic bounds of `arsinh`: both bounds at `x = 1/2`, where
`arsinh (1/2) = log ((1 + √5) / 2)`, and the upper bound at the boundary point `x = 0`. -/

open Real

namespace MathlibExtTest.Analysis.SpecialFunctions.ArsinhBounds

-- At `x = 1/2`: `log 1 ≤ arsinh (1/2) ≤ log 2`, so `0 ≤ arsinh (1/2) ≤ log 2`.
example : 0 ≤ arsinh (1 / 2) ∧ arsinh (1 / 2) ≤ log 2 := by
  have h1 := log_two_mul_le_arsinh (x := 1 / 2) (by norm_num)
  have h2 := arsinh_le_log_two_mul_add_one (x := 1 / 2) (by norm_num)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, log_one] at h1
  rw [show (2 : ℝ) * (1 / 2) + 1 = 2 by norm_num] at h2
  exact ⟨h1, h2⟩

-- The upper bound holds at the boundary point `x = 0`, where both sides vanish.
example : arsinh 0 ≤ log (2 * 0 + 1) := arsinh_le_log_two_mul_add_one le_rfl

end MathlibExtTest.Analysis.SpecialFunctions.ArsinhBounds
