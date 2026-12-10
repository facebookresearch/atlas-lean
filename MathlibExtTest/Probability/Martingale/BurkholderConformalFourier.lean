/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalFourier

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalFourier`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalFourier

open MathlibExt.Probability.Martingale.BurkholderConformal ComplexConjugate MeasureTheory
open scoped FourierTransform

/-- The four-point average multiplies the Fourier transform by `symA`. -/
example (h : ℝ) {φ : ℂ → ℂ} (hφ : Integrable φ) (ξ : ℂ) :
    𝓕 (latAvg h φ) ξ = (symA h ξ : ℂ) * 𝓕 φ ξ := by
  rw [show latAvg h φ = heatIt h φ 1 from rfl, fourier_heatIt h hφ 1 ξ, pow_one]

/-- The `ε`- and `ε̄`-modes have symbols `i·symD/(2h)` and `i·conj symD/(2h)`. -/
example {h : ℝ} (hh : h ≠ 0) {φ : ℂ → ℂ} (hφ : Integrable φ) (ξ : ℂ) :
    𝓕 (modeA h φ) ξ = Complex.I * symD h ξ / (2 * h) * 𝓕 φ ξ := by
  simpa [heatIt] using fourier_modeA_heatIt hh hφ 0 ξ

/-- Half the Beurling multiplier at `ξ = 1` is `1/2`. -/
example : halfMult 1 = 1 / 2 := by simp [halfMult]

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.fourier_comp_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.fourier_comp_add_right

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.fourier_fourComb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.fourier_fourComb

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.fourSym_latAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.fourSym_latAvg

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.fourSym_modeA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.fourSym_modeA

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.fourSym_modeC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.fourSym_modeC

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.fourier_heatIt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.fourier_heatIt

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.fourier_modeA_heatIt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.fourier_modeA_heatIt

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.fourier_modeC_heatIt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.fourier_modeC_heatIt

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.integral_mul_conj_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.integral_mul_conj_eq_fourier

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.integral_pathAvg_pair_beurScheme' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.integral_pathAvg_pair_beurScheme

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_bjMult_sub_halfMult_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_bjMult_sub_halfMult_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.tendsto_ratioErr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.tendsto_ratioErr

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.integral_bjMult_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.integral_bjMult_close

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.integral_pathAvg_pair_beurScheme_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.integral_pathAvg_pair_beurScheme_close

end MathlibExtTest.BurkholderConformalFourier
