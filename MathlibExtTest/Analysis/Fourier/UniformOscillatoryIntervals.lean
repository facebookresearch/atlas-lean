/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.UniformOscillatoryIntervals
import Mathlib.Tactic.FieldSimp

open Set Filter MeasureTheory intervalIntegral
open scoped Real FourierTransform Interval Topology

-- Lebl's literal sequence uses angular frequency n, not the Fourier character's 2πn.
-- Recover the sine integral by taking the imaginary part with the rescaled frequency.
example {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ => ∫ t in a..b, f t * Real.sin (n * t)) atTop (𝓝 0) := by
  let w (n : ℕ) : ℝ := -((n : ℝ) / (2 * π))
  have hw : Tendsto w atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_div_const
      (by positivity : 0 < 2 * π))).mono_right atBot_le_cocompact
  have hc : ContinuousOn (fun t => (f t : ℂ)) [[a, b]] :=
    uIcc_of_le hab ▸ Complex.continuous_ofReal.comp_continuousOn hf
  have hker (n : ℕ) : IntervalIntegrable (fun t => 𝐞 (-(t * w n)) • (f t : ℂ)) volume a b := by
    change IntervalIntegrable (fun t => (↑(𝐞 (-(t * w n))) : ℂ) * (f t : ℂ)) volume a b
    apply ContinuousOn.intervalIntegrable
    exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.mul continuous_const).neg)).continuousOn).mul hc
  have him (n : ℕ) (t : ℝ) : Complex.imCLM (𝐞 (-(t * w n)) • (f t : ℂ)) =
      f t * Real.sin (n * t) := by
    have he : 2 * π * (-(t * w n)) = n * t := by
      dsimp [w]; field_simp [Real.pi_ne_zero]
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, he, Complex.imCLM_apply,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im, mul_comm]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hw.eventually (eventually_small_fourier_integral_subintervals hab
    hc.intervalIntegrable hε)] with n hn
  have hit := Complex.imCLM.intervalIntegral_comp_comm (hker n)
  simp_rw [him] at hit
  rw [Real.dist_eq, sub_zero, hit, Complex.imCLM_apply]
  exact (Complex.abs_im_le_norm _).trans_lt
    (hn a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab))

-- The endpoints need not converge, and reversed intervals are allowed.
example {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ} (hf : IntervalIntegrable f volume a b)
    (u v : ℕ → Icc a b) :
    Tendsto (fun n : ℕ => ∫ t in (v n : ℝ)..(u n : ℝ), 𝐞 (-(t * n)) • f t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).mono_right atTop_le_cocompact
  filter_upwards [h.eventually (eventually_small_fourier_integral_subintervals hab hf hε)] with n hn
  simpa only [dist_zero_right] using hn _ (v n).2 _ (u n).2

-- The weight is fixed in the theorem: a frequency-dependent unit-norm weight can cancel
-- the character, leaving an integral of one at every frequency on the unit interval.
example (w : ℝ) : (∫ t in (0 : ℝ)..1, 𝐞 (-(t * w)) • (𝐞 (t * w) : ℂ)) = 1 := by
  have he (t : ℝ) : 𝐞 (-(t * w)) • (𝐞 (t * w) : ℂ) = 1 := by
    rw [Circle.smul_def, smul_eq_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    simp
  simp_rw [he]; simp
