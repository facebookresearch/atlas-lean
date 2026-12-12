/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.RealDeriv
import MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable

/-! # Wirtinger's inequality for periodic functions of mean zero -/

@[expose] public section

open MeasureTheory
open MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable

/-- If `P > 0` and `f : ℝ → ℝ` is `P`-periodic with zero integral over `[0,P]` and
continuous derivative `g`, then `(2π / P)² ∫ f² ≤ ∫ g²` over the same interval.

Sources: Derived from Parseval's identity (`hasSum_sq_fourierCoeffOn`) and integration by parts
(`norm_fourierCoeffOn_eq_of_hasDerivAt`). -/
theorem Function.Periodic.wirtinger_sq {f g : ℝ → ℝ} {P : ℝ} (hp : 0 < P)
    (hf : Function.Periodic f P) (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hm : (∫ t in 0..P, f t) = 0) :
    (2 * Real.pi / P) ^ 2 * (∫ t in 0..P, f t ^ 2) ≤ ∫ t in 0..P, g t ^ 2 := by
  let F : ℝ → ℂ := fun t => f t
  let G : ℝ → ℂ := fun t => g t
  have hF : Continuous F := Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2
    fun t => (hd t).continuousAt)
  have hG : Continuous G := Complex.continuous_ofReal.comp hg
  have hFp : Function.Periodic F P := fun t => congrArg Complex.ofReal (hf t)
  have hf0 : fourierCoeffOn hp F 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp [F, intervalIntegral.integral_ofReal, hm]
  have hA := hasSum_sq_fourierCoeffOn hp (memLp_of_continuousOn_Ioc hF)
  have hB := hasSum_sq_fourierCoeffOn hp (memLp_of_continuousOn_Ioc hG)
  let c := 2 * Real.pi / P
  have hc : 0 < c := by dsimp [c]; positivity
  have hcoeff (n : ℤ) : c ^ 2 * ‖fourierCoeffOn hp F n‖ ^ 2 ≤ ‖fourierCoeffOn hp G n‖ ^ 2 := by
    by_cases hn : n = 0
    · simp [hn, hf0, sq_nonneg]
    have habs : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |n| by cases abs_cases n with
        | inl h => omega
        | inr h => omega)
    have he := norm_fourierCoeffOn_eq_of_hasDerivAt hp hFp (fun t => (hd t).ofReal_comp)
      (hG.intervalIntegrable 0 P) hn
    have hs : c * ‖fourierCoeffOn hp F n‖ ≤ ‖fourierCoeffOn hp G n‖ := by
      rw [he]
      have hi : c * (P / (2 * Real.pi * |(n : ℝ)|)) = 1 / |(n : ℝ)| := by
        dsimp [c]
        field_simp
      rw [← mul_assoc, hi]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by linarith)).2 habs)
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) hs 2
  have hs := hasSum_le hcoeff (hA.mul_left (c ^ 2)) hB
  simp only [F, G, sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hp)).mp
  convert hs using 1 <;> ring
