/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.TranslatedKernelLipschitz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory intervalIntegral Set
open scoped NNReal Interval

-- The literal exercise allows f to be continuous on the interval alone.
example {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    {K : ℝ≥0} (hg : LipschitzWith K g) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x => ∫ t in a..b, g (t - x) * f t) :=
  ⟨_, lipschitzWith_integral_translated_kernel hab
    ((uIcc_of_le hab ▸ hf : ContinuousOn f [[a, b]]).intervalIntegrable) hg⟩

private lemma mass_abs_id : (∫ t in (-1 : ℝ)..1, |t|) = 1 := by
  have hl : (∫ t in (-1 : ℝ)..0, |t|) = ∫ t in (-1 : ℝ)..0, -t := by
    apply integral_congr; intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    exact abs_of_nonpos ht.2
  have hr : (∫ t in (0 : ℝ)..1, |t|) = ∫ t in (0 : ℝ)..1, t := by
    apply integral_congr; intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact abs_of_nonneg ht.1
  rw [← integral_add_adjacent_intervals (b := 0) (continuous_abs.intervalIntegrable _ _)
    (continuous_abs.intervalIntegrable _ _), hl, hr, intervalIntegral.integral_neg,
    integral_id, integral_id]
  norm_num

-- The signed mass vanishes, but the sharp universal constant is one, not zero.
example (C : ℝ≥0) : (∫ t in (-1 : ℝ)..1, t) = 0 ∧
    ((∀ g : ℝ → ℝ, LipschitzWith 1 g →
      LipschitzWith C (fun x => ∫ t in (-1 : ℝ)..1, g (t - x) * t)) ↔ 1 ≤ C) := by
  constructor
  · rw [integral_id]; norm_num
  · simpa only [id_eq, mass_abs_id, NNReal.one_le_coe] using
      integral_translated_kernel_bound_iff (by norm_num : (-1 : ℝ) ≤ 1) continuous_id.continuousOn C

-- In particular a candidate bound strictly below one is defeated by an actual kernel.
example : ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
    ¬ LipschitzWith (1 / 2) (fun x => ∫ t in (-1 : ℝ)..1, g (t - x) * t) := by
  by_contra! h
  have hh := (integral_translated_kernel_bound_iff (by norm_num : (-1 : ℝ) ≤ 1)
    (f := id) continuous_id.continuousOn (1 / 2)).mp h
  norm_num [mass_abs_id] at hh

-- No positive mass or strictly positive interval length is needed.
example (a : ℝ) (g : ℝ → ℝ) (hg : LipschitzWith 1 g) :
    LipschitzWith 0 (fun x => ∫ t in a..a, g (t - x) * (t ^ 2 + 1)) := by
  apply (integral_translated_kernel_bound_iff (le_refl a) (f := fun t => t ^ 2 + 1)
    (by fun_prop) 0).mpr (by simp) _ hg
