/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/A_SpherePacking.lean`, lines 12–17 and 33–50 (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: `Euclidean`, `TestFunction`, `unitBallVolume`, `FullAdmissible`,
`fullQuotient`, and `fullQuotientSet`.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Admissible functions for the full Cohn–Elkies linear program

The feasible class consists of complex Schwartz functions whose values and Euclidean Fourier
transforms are real, without a radiality or normalization hypothesis. The exterior sign condition
starts at radius one. A compactly supported autocorrelation supplies a feasible function, and
Fourier inversion bounds every feasible quotient below.

## References

* H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003),
  Theorem 3.1, for the radius-one sign convention and the center-density bound.
* OpenAI, `ComparatorChallenges/A_SpherePacking.lean`, lines 12–54, for the Schwartz formulation.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap

namespace MathlibExt.Geometry

namespace CohnElkies

/-- The real Euclidean space `ℝ^d`, as `EuclideanSpace ℝ (Fin d)`. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Complex Schwartz test functions on the full Euclidean space. -/
abbrev TestFunction (d : ℕ) := 𝓢(Euclidean d, ℂ)

/-- The number `π ^ ((d : ℝ) / 2) / Γ((d : ℝ) / 2 + 1)`, the volume of the unit ball of `ℝ^d`
(`volume_real_ball_eq_unitBallVolume`); it is `1` for `d = 0`. -/
def unitBallVolume (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- The unit ball of `ℝ^d` has volume `unitBallVolume d`, in every dimension including zero. -/
theorem volume_real_ball_eq_unitBallVolume (d : ℕ) :
    volume.real (ball (0 : Euclidean d) 1) = unitBallVolume d := by
  cases d with
  | zero =>
    rw [Measure.real, volume_euclideanSpace_eq_dirac]
    simp [unitBallVolume]
  | succ n =>
    rw [Measure.real, EuclideanSpace.volume_ball, unitBallVolume]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_div_two_eq_sqrt _ Real.pi_pos.le,
      Real.rpow_natCast]

end CohnElkies

namespace PackingBounds

/-- An admissible function for the full Cohn–Elkies program in dimension `d`: a complex Schwartz
function `f` on `ℝ^d` such that `f` and its Fourier transform `f̂` are real-valued, `f̂ ≥ 0`
everywhere, `f̂(0) > 0`, and `f(x) ≤ 0` whenever `‖x‖ ≥ 1`. The Fourier transform uses Lebesgue
measure and the character with exponent `-2πi⟪x, ξ⟫`. -/
structure FullAdmissible (d : ℕ) where
  /-- The underlying complex Schwartz function on `ℝ^d`. -/
  function : CohnElkies.TestFunction d
  /-- The spatial values are real. -/
  real : ∀ x : CohnElkies.Euclidean d, (function x).im = 0
  /-- The Fourier values are real. -/
  fourier_real : ∀ x : CohnElkies.Euclidean d, ((𝓕 function) x).im = 0
  /-- The Fourier values are nonnegative everywhere. -/
  fourier_nonneg : ∀ x : CohnElkies.Euclidean d, 0 ≤ ((𝓕 function) x).re
  /-- The Fourier value at zero is strictly positive. -/
  fourier_zero_pos : 0 < ((𝓕 function) (0 : CohnElkies.Euclidean d)).re
  /-- Spatial values are nonpositive on and outside the unit sphere. -/
  outside_nonpos : ∀ x : CohnElkies.Euclidean d, 1 ≤ ‖x‖ → (function x).re ≤ 0

/-- The ratio of the spatial and Fourier values at zero, both real. -/
def fullQuotient {d : ℕ} (f : FullAdmissible d) : ℝ :=
  (f.function (0 : CohnElkies.Euclidean d)).re / ((𝓕 f.function) (0 : CohnElkies.Euclidean d)).re

/-- All quotients of admissible functions in dimension `d`. -/
def fullQuotientSet (d : ℕ) : Set ℝ := Set.range (fullQuotient (d := d))

open CohnElkies

private def bump (d : ℕ) : ContDiffBump (0 : Euclidean d) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def testBump (d : ℕ) : TestFunction d :=
  ((bump d).hasCompactSupport.toSchwartzMap (bump d).contDiff).postcompCLM Complex.ofRealCLM

private lemma testBump_apply (d : ℕ) (x : Euclidean d) : testBump d x = ((bump d x : ℝ) : ℂ) :=
  rfl

private lemma fourier_at_zero {d : ℕ} (f : TestFunction d) : 𝓕 f 0 = ∫ x, f x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp

private lemma fourier_bump_real (d : ℕ) (x : Euclidean d) : (𝓕 (testBump d) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  rw [← integral_neg_eq_self (fun y : Euclidean d ↦
    Complex.exp ((↑(-2 * Real.pi * inner ℝ y x) * Complex.I)) • testBump d y)]
  apply integral_congr_ae
  filter_upwards with y
  simp [testBump_apply, (bump d).neg, inner_neg_left, smul_eq_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]

private def autoBump (d : ℕ) : TestFunction d :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (testBump d) (testBump d)

private lemma autoBump_apply (d : ℕ) (x : Euclidean d) :
    autoBump d x = ((∫ y, bump d y * bump d (x - y) : ℝ) : ℂ) := by
  rw [autoBump, SchwartzMap.convolution_apply, MeasureTheory.convolution_def,
    ← integral_complex_ofReal]
  simp only [testBump_apply, ContinuousLinearMap.mul_apply', Complex.ofReal_mul]

private lemma autoBump_fourier (d : ℕ) (x : Euclidean d) :
    𝓕 (autoBump d) x = ((𝓕 (testBump d) x).re : ℂ) ^ 2 := by
  have h : ((𝓕 (testBump d) x).re : ℂ) = 𝓕 (testBump d) x :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (fourier_bump_real d x))
  rw [autoBump, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, h, sq]
  rfl

private lemma autoBump_outside {d : ℕ} {x : Euclidean d} (hx : 1 ≤ ‖x‖) : autoBump d x = 0 := by
  rw [autoBump_apply]
  suffices h : (∫ y, bump d y * bump d (x - y)) = 0 by simp [h]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_contra! hn
  obtain ⟨hy, hxy⟩ := mul_ne_zero_iff.mp hn
  have small {z : Euclidean d} (hz : bump d z ≠ 0) : ‖z‖ < 1 / 4 := by
    have hm : z ∈ Function.support (bump d) := hz
    rw [(bump d).support_eq, mem_ball, dist_zero_right] at hm
    exact hm
  have h := norm_add_le (x - y) y
  rw [sub_add_cancel] at h
  linarith [small hy, small hxy]

/-- Feasibility in every dimension: the self-convolution of an even, nonnegative smooth bump
supported in a ball of radius `1/4` has a nonnegative Fourier transform and vanishes outside the
unit ball. -/
theorem fullAdmissible_nonempty (d : ℕ) : Nonempty (FullAdmissible d) := by
  refine ⟨⟨autoBump d, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩⟩
  · simp [autoBump_apply]
  · simp only [autoBump_fourier, ← Complex.ofReal_pow, Complex.ofReal_im]
  · simp only [autoBump_fourier, ← Complex.ofReal_pow, Complex.ofReal_re, sq_nonneg]
  · rw [autoBump_fourier, ← Complex.ofReal_pow, Complex.ofReal_re, fourier_at_zero]
    simp only [testBump_apply, integral_complex_ofReal, Complex.ofReal_re]
    exact pow_pos ((bump d).integral_pos (μ := volume)) _
  · simp [autoBump_outside hx]

private lemma norm_eq_re {z : ℂ} (hi : z.im = 0) (hp : 0 ≤ z.re) : ‖z‖ = z.re := by
  have hz : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)
  calc ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hz.symm
    _ = z.re := by simp [Real.norm_eq_abs, abs_of_nonneg hp]

/-- Every admissible function is bounded in absolute value by its spatial value at zero,
by Fourier inversion and nonnegativity of the Fourier transform. -/
theorem FullAdmissible.norm_function_le_re_function_zero {d : ℕ} (f : FullAdmissible d)
    (x : Euclidean d) :
    ‖f.function x‖ ≤ (f.function 0).re := by
  let g := 𝓕 f.function
  have hinv (y : Euclidean d) : f.function y = 𝓕 (g : Euclidean d → ℂ) (-y) := by
    calc f.function y = 𝓕⁻ g y := by simp [g]
      _ = _ := by rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  have hzero : f.function 0 = ∫ v, g v := by
    rw [hinv 0, neg_zero, ← SchwartzMap.fourier_coe g, fourier_at_zero]
  calc ‖f.function x‖ ≤ ∫ v, ‖g v‖ := by rw [hinv x]; apply Real.norm_fourier_le_integral_norm
    _ = ∫ v, (g v).re := integral_congr_ae (.of_forall fun v ↦
      norm_eq_re (f.fourier_real v) (f.fourier_nonneg v))
    _ = (f.function 0).re := by rw [hzero]; exact integral_re g.integrable

/-- Every admissible quotient is at least the reciprocal unit-ball volume. This lower bound
is independent of the choice of test function, not just positive for each individual function. -/
theorem FullAdmissible.inv_unitBallVolume_le_fullQuotient {d : ℕ} (f : FullAdmissible d) :
    (unitBallVolume d)⁻¹ ≤ fullQuotient f := by
  let B := ball (0 : Euclidean d) 1
  let a := (f.function 0).re
  have hv : 0 < unitBallVolume d := by unfold unitBallVolume; positivity
  have ha : ∀ x, (f.function x).re ≤ a := fun x ↦
    (Complex.re_le_norm _).trans (f.norm_function_le_re_function_zero x)
  have hf : Integrable (fun x ↦ (f.function x).re) := f.function.integrable.re
  have hle : (𝓕 f.function 0).re ≤ unitBallVolume d * a := calc
    (𝓕 f.function 0).re = ∫ x, (f.function x).re := by
      rw [fourier_at_zero]; exact (integral_re f.function.integrable).symm
    _ ≤ ∫ x, B.indicator (fun _ ↦ a) x := by
      have hB : IntegrableOn (fun _ : Euclidean d ↦ a) B volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      apply integral_mono hf ((integrable_indicator_iff measurableSet_ball).mpr hB)
      intro x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]; exact ha x
      · rw [indicator_of_notMem hx]
        apply f.outside_nonpos
        simpa only [B, mem_ball, dist_zero_right, not_lt] using hx
    _ = unitBallVolume d * a := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        volume_real_ball_eq_unitBallVolume]
  rw [fullQuotient, le_div_iff₀ f.fourier_zero_pos, inv_mul_eq_div, div_le_iff₀ hv]
  simpa only [mul_comm] using hle

/-- The full quotient range is nonempty in every dimension. -/
theorem fullQuotientSet_nonempty (d : ℕ) : (fullQuotientSet d).Nonempty := by
  obtain ⟨f⟩ := fullAdmissible_nonempty d
  exact ⟨fullQuotient f, f, rfl⟩

/-- The full range is bounded below, so its real infimum is not the unbounded-set default. -/
theorem fullQuotientSet_bddBelow (d : ℕ) : BddBelow (fullQuotientSet d) := by
  refine ⟨(CohnElkies.unitBallVolume d)⁻¹, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact f.inv_unitBallVolume_le_fullQuotient

/-- The reciprocal ball volume is a lower bound even after taking the full infimum. -/
theorem inv_unitBallVolume_le_sInf_fullQuotientSet (d : ℕ) :
    (CohnElkies.unitBallVolume d)⁻¹ ≤ sInf (fullQuotientSet d) := by
  apply le_csInf (fullQuotientSet_nonempty d)
  rintro _ ⟨f, rfl⟩
  exact f.inv_unitBallVolume_le_fullQuotient

/-- The infimum is strictly positive without assuming the existence of a minimizer. -/
theorem sInf_fullQuotientSet_pos (d : ℕ) : 0 < sInf (fullQuotientSet d) := by
  apply lt_of_lt_of_le _ (inv_unitBallVolume_le_sInf_fullQuotientSet d)
  unfold CohnElkies.unitBallVolume
  positivity

/-- At dimension zero the Fourier integral is evaluation at the only point, so the full
quotient range is exactly `{1}`. -/
theorem fullQuotientSet_zero : fullQuotientSet 0 = {1} := by
  have h (f : FullAdmissible 0) : fullQuotient f = 1 := by
    have hF : 𝓕 f.function 0 = f.function 0 := by
      rw [fourier_at_zero, volume_euclideanSpace_eq_dirac, integral_dirac]
    rw [fullQuotient, hF, div_self]
    simpa only [← hF] using f.fourier_zero_pos.ne'
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · obtain ⟨f⟩ := fullAdmissible_nonempty 0
    exact ⟨f, h f⟩
  · rintro _ ⟨f, rfl⟩
    exact h f

end PackingBounds

end MathlibExt.Geometry
