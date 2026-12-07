/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.ThreeEighths

/-! Tests for the product and solved forms of the value of `Γ(3/8)`. -/

open Real

-- Solving the product formula for Γ(3/8) gives the printed expression.
private theorem quotient_eq_printed_form :
    (√π * Gamma (1 / 8)) / (Gamma (1 / 4) * √(√2 + 1)) =
      √π * √(√2 - 1) * (Gamma (1 / 4))⁻¹ * Gamma (1 / 8) := by
  have hquarter : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  have hroot : 0 < √(√(2 : ℝ) + 1) :=
    sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sqrt_nonneg _) zero_lt_one)
  calc
    _ = Gamma (3 / 8) := by
      apply (div_eq_iff (mul_ne_zero hquarter.ne' hroot.ne')).2
      simpa only [← mul_assoc] using Gamma_three_eighths_mul.symm
    _ = _ := Gamma_three_eighths

-- The radicand from the product form gives a wrong value in the solved form.
private theorem Gamma_three_eighths_ne_add_one_radical :
    Gamma (3 / 8) ≠ √π * √(√2 + 1) * (Gamma (1 / 4))⁻¹ * Gamma (1 / 8) := by
  have hsqrt : 1 ≤ √(2 : ℝ) := one_le_sqrt.mpr (by norm_num)
  have hroot : √(√(2 : ℝ) - 1) < √(√(2 : ℝ) + 1) :=
    sqrt_lt_sqrt (sub_nonneg.mpr hsqrt) (by linarith)
  have hquarter : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  have heighth : 0 < Gamma (1 / 8) := Gamma_pos_of_pos (by norm_num)
  have hscaled := mul_lt_mul_of_pos_left hroot (sqrt_pos_of_pos pi_pos)
  have hinv := mul_lt_mul_of_pos_right hscaled (inv_pos.mpr hquarter)
  rw [Gamma_three_eighths]
  exact ne_of_lt (mul_lt_mul_of_pos_right hinv heighth)
