/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.GeometricTailMoments
import Mathlib.MeasureTheory.Measure.Count

open Set MeasureTheory Filter Real
open scoped NNReal ENNReal

-- On counting measure the constant one has no tail at or above the first tested threshold,
-- but infinite mass below it. The low-value condition cannot be discarded.
example : (∑' n : ℕ, (2 : ℝ≥0∞) ^ (n + 1) *
    Measure.count {_x : ℕ | (2 : ℝ≥0) ^ (n + 1) < 1}) = 0 ∧
    ¬(∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂Measure.count) < ∞ := by
  have h (n : ℕ) : ¬(2 : ℝ≥0) ^ (n + 1) < 1 := not_lt.mpr (one_le_pow₀ (by norm_num))
  refine ⟨by simp [h], fun hi ↦ ?_⟩
  have hlo := ((lintegral_lt_top_iff_geometric_tails (μ := (Measure.count : Measure ℕ))
    (f := fun _ ↦ (1 : ℝ≥0)) aemeasurable_const (r := 2) (by norm_num)).mp hi).1
  simp [Measure.count_univ] at hlo

-- In the converse direction, a function with a gap above zero has no small values to integrate.
example (f : ℕ → ℝ≥0) (hgap : ∀ n, f n ≤ 3 → f n = 0)
    (ht : (∑' k : ℕ, (3 : ℝ≥0∞) ^ (k + 1) * Measure.count {n | 3 ^ (k + 1) < f n}) < ∞) :
    (∫⁻ n, (f n : ℝ≥0∞) ∂Measure.count) < ∞ := by
  apply (lintegral_lt_top_iff_geometric_tails Measurable.of_discrete.aemeasurable
    (r := 3) (by norm_num)).mpr
  refine ⟨?_, ht⟩
  have he : (fun n ↦ (f n : ℝ≥0∞)) =ᵐ[Measure.count.restrict {n | f n ≤ 3}] 0 :=
    (ae_restrict_mem MeasurableSet.of_discrete).mono fun n hn ↦ by simp [hgap n hn]
  simp [lintegral_congr_ae he]

-- The integrability-to-tails direction still applies at p = 1/2, below the normed range.
example {f : Bool → ℝ} {μ : Measure Bool} [IsFiniteMeasure μ]
    (hf : MemLp f (ENNReal.ofReal (1 / 2)) μ) :
    (∑' n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1)) ^ (1 / 2 : ℝ) * μ {x | 2 ^ (n + 1) < |f x|}) < ∞ := by
  simpa only [Real.norm_eq_abs] using
    (memLp_iff_dyadic_strict_tail_sum_lt_top Measurable.of_discrete.aestronglyMeasurable
      (p := 1 / 2) (by norm_num)).mp hf

-- At p = 1 a constant at the first threshold is excluded by every strict tail.
example {μ : Measure ℝ} [IsFiniteMeasure μ] : MemLp (fun _ : ℝ ↦ (2 : ℝ)) 1 μ := by
  have H := memLp_iff_dyadic_strict_tail_sum_lt_top (μ := μ) (f := fun _ ↦ (2 : ℝ))
    aestronglyMeasurable_const (p := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at H
  apply H.mpr
  have h (n : ℕ) : ¬(2 : ℝ) ^ (n + 1) < 2 := not_lt.mpr (by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ n + 1 by omega))
  simp [h]
