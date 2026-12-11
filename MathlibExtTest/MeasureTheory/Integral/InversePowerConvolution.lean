/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.InversePowerConvolution

open Filter MeasureTheory
open scoped ENNReal

-- At exponent zero the kernel is one, even for signed inputs.
example (f : ℝ → ℝ) (hf : Integrable f) : ∀ᵐ x : ℝ, Integrable (fun t : ℝ ↦ f (x - t)) := by
  simpa using ae_integrable_inverse_power_convolution (a := 0) le_rfl zero_lt_one hf

-- At exponent one half the extended integral of the absolute value is genuinely finite a.e.
example (f : ℝ → ℝ) (hf : Integrable f) : ∀ᵐ x : ℝ,
    (∫⁻ t : ℝ, ENNReal.ofReal (|f (x - t)| * |t| ^ (-(1 / 2 : ℝ)))) ≠ ∞ := by
  have h := ae_lintegral_inverse_power_convolution_lt_top (a := 1 / 2) (by norm_num) (by norm_num)
    hf.abs (fun _ ↦ abs_nonneg _)
  exact h.mono fun _ hx ↦ hx.ne

-- The same integrable input can have a finite potential almost everywhere but not at every point.
example : ∃ f : ℝ → ℝ, (∀ᵐ x : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal
    (f (x - t) * |t| ^ (-(1 / 2 : ℝ)))) < ∞) ∧
    ¬∀ x : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal (f (x - t) * |t| ^ (-(1 / 2 : ℝ)))) < ∞ := by
  obtain ⟨f, hn, hi, hz⟩ := exists_infinite_inverse_power_convolution_at_zero
    (a := 1 / 2) (by norm_num)
  refine ⟨f, ae_lintegral_inverse_power_convolution_lt_top (by norm_num) (by norm_num) hi hn, ?_⟩
  intro hall
  have hzero := hall 0
  simp only [zero_sub, hz, lt_self_iff_false] at hzero

-- The exceptional-point construction still works at exponent one, outside the exercise range.
example : ∃ f : ℝ → ℝ, Integrable f ∧ (∫⁻ t : ℝ, ENNReal.ofReal (f (-t) * |t|⁻¹)) = ∞ := by
  obtain ⟨f, _, hi, hz⟩ := exists_infinite_inverse_power_convolution_at_zero (a := 1) zero_lt_one
  exact ⟨f, hi, by simpa only [Real.rpow_neg_one] using hz⟩
