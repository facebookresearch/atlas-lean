/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueBoundEight

/-!
# Oesterlé's residue bound (3.4.8): API checks
-/

@[expose] public section

open MetaMathlibExt

/-- At `x = 1` the integral vanishes. -/
example : mellinInv 2 (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) (1 : ℝ)⁻¹ = 0 := by
  rw [(mellinInv_div_sub_one_mul_inv_sub_half_pow_three one_lt_two one_pos).1]
  norm_num

#check @mellinInv_div_sub_one_mul_inv_sub_half_pow_three

/-- The transform of `ν` at `s = 2` is `2`: the unit mass at `1` and Lebesgue measure on
`(1, ∞)` each contribute `1`. -/
example : ∫ t in Set.Ioi 0, (t : ℂ) ^ (-(2 : ℂ)) ∂OesterleResidueBoundEight.nu = 2 := by
  rw [OesterleResidueBoundEight.transform_nu (by norm_num)]
  norm_num

/-- `ν` has an atom of mass `1` at `1`, which Lebesgue measure does not see. -/
example : OesterleResidueBoundEight.nu {1} = 1 := by
  simp [OesterleResidueBoundEight.nu]

#check @MetaMathlibExt.mellinInv_div_sub_one_mul_inv_sub_half_pow_three_le
