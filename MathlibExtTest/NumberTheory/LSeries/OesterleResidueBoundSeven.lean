/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueBoundSeven

/-!
# Oesterlé's residue bound (3.4.7): API checks
-/

@[expose] public section

open MetaMathlibExt

#check @mellinInv_sq_mul_inv_sub_half_pow_five

/-- At `x = 1` the integral vanishes. -/
example : mellinInv 1 (fun s => s ^ 2 * ((s - 1 / 2) ^ 5)⁻¹) (1 : ℝ)⁻¹ = 0 := by
  rw [(mellinInv_sq_mul_inv_sub_half_pow_five (by norm_num) one_pos).1]
  simp
