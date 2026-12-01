/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import MathlibExt.Analysis.Fourier.AddCircle.WienerOneOverF
public import MathlibExt.Analysis.Fourier.ZTransform
public import MathlibExt.Analysis.FunctionalAnalysis.IntConvolution

import MathlibExt.Analysis.Normed.Lp.DualC0
import Mathlib.Tactic.Ring

/-! # The discrete-time Fourier transform on the unit circle -/

@[expose] public section

open AddCircle ContinuousMap Filter
open scoped lp Real

namespace MathlibExt.Analysis.Fourier.DiscreteTimeFourier

open MathlibExt.Analysis.FunctionalAnalysis.IntConvolution
  (intConv l1Conv l1Conv_apply tsum_norm_l1)
open MathlibExt.Analysis.Fourier.ZTransform (roc zTerm zTransform zTransform_intConv)
open MathlibExt.Analysis.WienerOneOverFWanted.Analysis.WienerOneOverF (InWienerAlgebra)

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The transform of an absolutely summable sequence as a continuous function on the unit
additive circle. The minus sign is on the frequency index of the Fourier character. -/
noncomputable def dtft (x : ℓ¹(ℤ, ℂ)) : C(UnitAddCircle, ℂ) :=
  ∑' n : ℤ, x n • fourier (T := (1 : ℝ)) (-n)

private lemma summable_input_norm (x : ℓ¹(ℤ, ℂ)) : Summable fun n : ℤ => ‖x n‖ :=
  MathlibExt.Analysis.Normed.Lp.DualC0.summable_norm_lp_one x

/-- The series of negative characters weighted by the signal converges in the supremum norm. -/
lemma hasSum_dtft (x : ℓ¹(ℤ, ℂ)) :
    HasSum (fun n : ℤ => x n • fourier (T := (1 : ℝ)) (-n)) (dtft x) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul, fourier_norm, mul_one] using summable_input_norm x

/-- The character series also converges absolutely at each frequency. -/
lemma summable_norm_dtft_term (x : ℓ¹(ℤ, ℂ)) (u : UnitAddCircle) :
    Summable fun n : ℤ => ‖x n * fourier (-n) u‖ := by
  simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using summable_input_norm x

/-- Evaluation of the continuous transform is the sum of the pointwise character series. -/
lemma dtft_apply (x : ℓ¹(ℤ, ℂ)) (u : UnitAddCircle) :
    dtft x u = ∑' n : ℤ, x n * fourier (-n) u := by
  have h := (ContinuousMap.evalCLM ℂ u).hasSum (hasSum_dtft x)
  exact h.tsum_eq.symm

/-- The supremum norm of the transform is bounded by the signal's ℓ¹ norm. -/
lemma norm_dtft_le (x : ℓ¹(ℤ, ℂ)) : ‖dtft x‖ ≤ ‖x‖ := by
  have hs : Summable fun n : ℤ => ‖x n • fourier (T := (1 : ℝ)) (-n)‖ := by
    simpa only [norm_smul, fourier_norm, mul_one] using summable_input_norm x
  simpa only [dtft, norm_smul, fourier_norm, mul_one, tsum_norm_l1] using
    (norm_tsum_le_tsum_norm hs)

/-- On real frequencies, the character convention is $e^{-2\pi i\nu n}$. -/
lemma dtft_coe_real (x : ℓ¹(ℤ, ℂ)) (ν : ℝ) :
    dtft x (ν : UnitAddCircle) =
      ∑' n : ℤ, x n * Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * n) := by
  rw [dtft_apply]
  congr 1
  funext n
  rw [fourier_coe_apply]
  congr 2
  simp only [Int.cast_neg, Complex.ofReal_one, div_one]
  ring

/-- Viewed as a function of real frequency, the transform is continuous. -/
lemma continuous_dtft_real (x : ℓ¹(ℤ, ℂ)) :
    Continuous fun ν : ℝ => dtft x (ν : UnitAddCircle) :=
  (dtft x).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))

/-- Increasing real frequency by one does not change the transform. -/
lemma periodic_dtft_real (x : ℓ¹(ℤ, ℂ)) :
    Function.Periodic (fun ν : ℝ => dtft x (ν : UnitAddCircle)) 1 := by
  intro ν
  change dtft x ((ν + 1 : ℝ) : UnitAddCircle) = dtft x (ν : UnitAddCircle)
  rw [AddCircle.coe_add_period]

/-- The forward transform uses negative characters, so its coefficient at index $n$ is $x_{-n}$.
This also fixes the sign convention for inversion. -/
lemma fourierCoeff_dtft (x : ℓ¹(ℤ, ℂ)) (n : ℤ) :
    fourierCoeff (dtft x) n = x (-n) := by
  have hs : Summable fun k : ℤ => ‖x (-k)‖ :=
    (Equiv.neg ℤ).summable_iff.mpr (summable_input_norm x)
  have h := congrFun (fourierCoeff_tsum_fourier_smul (T := (1 : ℝ)) hs) n
  rw [← h]
  congr 1
  funext u
  rw [dtft_apply]
  simpa only [Equiv.neg_apply, neg_neg, smul_eq_mul, mul_comm] using
    ((Equiv.neg ℤ).tsum_eq (fun k : ℤ => x k * fourier (-k) (u : UnitAddCircle))).symm

/-- The transform, as a continuous periodic function, belongs to the Wiener algebra. -/
lemma dtft_inWienerAlgebra (x : ℓ¹(ℤ, ℂ)) : InWienerAlgebra (dtft x) := by
  have hs : Summable (fun n : ℤ => x (-n)) :=
    (Equiv.neg ℤ).summable_iff.mpr (summable_input_norm x).of_norm
  exact hs.congr fun n => (fourierCoeff_dtft x n).symm

/-- The values of the transform recover the original sequence by integrating against the
positive character. Lebesgue measure on the unit interval needs no further normalization. -/
lemma dtft_inversion (x : ℓ¹(ℤ, ℂ)) (n : ℤ) :
    (∫ ν in (0 : ℝ)..1, dtft x (ν : UnitAddCircle) *
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * n)) = x n := by
  calc
    _ = fourierCoeff (dtft x) (-n) := by
      rw [fourierCoeff_eq_intervalIntegral _ _ 0]
      simp only [zero_add, one_div, inv_one, one_smul, neg_neg, smul_eq_mul]
      apply intervalIntegral.integral_congr
      intro ν _
      change _ = fourier (T := (1 : ℝ)) n (ν : UnitAddCircle) * dtft x (ν : UnitAddCircle)
      rw [fourier_coe_apply]
      simp only [Complex.ofReal_one, div_one]
      ring_nf
    _ = x n := by rw [fourierCoeff_dtft, neg_neg]

/-- The bilateral z-transform at a unit-circle point is the discrete-time transform. -/
lemma dtft_eq_zTransform (x : ℓ¹(ℤ, ℂ)) (u : UnitAddCircle) :
    dtft x u = zTransform x (AddCircle.toCircle u : ℂ) := by
  rw [dtft_apply, zTransform]
  congr 1
  funext n
  simp only [zTerm, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

private lemma unit_mem_roc (x : ℓ¹(ℤ, ℂ)) (u : UnitAddCircle) :
    (AddCircle.toCircle u : ℂ) ∈ roc x := by
  refine ⟨Circle.coe_ne_zero _, ?_⟩
  simpa only [zTerm, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one] using
    summable_input_norm x

/-- The transform takes the native ℓ¹ convolution to multiplication on the circle. -/
lemma dtft_l1Conv (x y : ℓ¹(ℤ, ℂ)) : dtft (l1Conv x y) = dtft x * dtft y := by
  ext u
  simp only [ContinuousMap.mul_apply, dtft_eq_zTransform]
  have hc : ((l1Conv x y : ℓ¹(ℤ, ℂ)) : ℤ → ℂ) = intConv x y := funext (l1Conv_apply x y)
  rw [hc]
  exact zTransform_intConv (unit_mem_roc x u) (unit_mem_roc y u)

end MathlibExt.Analysis.Fourier.DiscreteTimeFourier
