/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BeurlingAhlforsInterpolation

/-! Tests for `MathlibExt.Analysis.BeurlingAhlforsInterpolation`. -/

set_option autoImplicit false

namespace MathlibExtTest.BeurlingAhlforsInterpolation

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsInterpolation

/-- `‖B‖₂ ≤ 1`. -/
example : MathlibExt.Analysis.BeurlingAhlfors.beurlingNorm 2 ≤ 1 :=
  beurlingNorm_le_of_isBound zero_le_one isBound_two_one

/-- At `p = 5` the bound is `1.575 · 4 = 6.3`. -/
example : beurlingNorm 5 ≤ 63 / 10 := by
  have h := beurlingNorm_le_banuelosJanakiraman_of_two_le (p := 5) (by norm_num)
  rw [pstar_eq_self (by norm_num)] at h
  norm_num at h ⊢
  exact h

/-- The certificate at the worst point region, `p = 39/8`. -/
example : (99 / 2 : ℝ) ^ (11 * ((39 / 8 : ℝ) - 2) / (14 * (39 / 8))) ≤ 1575 / 1000 * (39 / 8 - 1) :=
  rpow_interp_le (by norm_num) (by norm_num)

/-- Riesz–Thorin at `r = 11/2`, `p = 4` (`θ = 11/14`). -/
example : IsBound 4 (Real.sqrt (2 * (11 / 2) * (11 / 2 - 1)) ^ (11 / 14 : ℝ)) :=
  isBound_interp (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.norm_integral_beurlingTransform_mul_conj_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.norm_integral_beurlingTransform_mul_conj_le_two

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.eLpNorm_beurlingTransform_le_of_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.eLpNorm_beurlingTransform_le_of_pairing

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_two_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_two_one

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.beurlingTransform_stepFun_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.beurlingTransform_stepFun_ae

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.simpleFunc_eq_stepFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.simpleFunc_eq_stepFun

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.norm_integral_beurlingTransform_simple_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.norm_integral_beurlingTransform_simple_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.tendsto_toReal_eLpNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.tendsto_toReal_eLpNorm

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.tendsto_integral_beurlingTransform_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.tendsto_integral_beurlingTransform_mul

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.norm_integral_beurlingTransform_mul_conj_le_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.norm_integral_beurlingTransform_mul_conj_le_interp

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_interp

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.rpow_le_of_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.rpow_le_of_pow_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.interval_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.interval_cert

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.rpow_interp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.rpow_interp_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_rpow_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_rpow_interp

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_banuelosJanakiraman_of_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_banuelosJanakiraman_of_two_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.beurlingNorm_le_banuelosJanakiraman_of_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.beurlingNorm_le_banuelosJanakiraman_of_two_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_banuelosJanakiraman_ge_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_banuelosJanakiraman_ge_two

end MathlibExtTest.BeurlingAhlforsInterpolation
