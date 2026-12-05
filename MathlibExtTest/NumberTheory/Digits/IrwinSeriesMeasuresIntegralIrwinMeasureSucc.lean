/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasuresIntegralIrwinMeasureSucc
import Mathlib.Tactic.NormNum

/-!
# Tests for digit decomposition of the Irwin measures
-/

namespace MathlibExtTest.NumberTheory.Digits.IrwinSeriesMeasuresIntegralIrwinMeasureSucc

open scoped BigOperators
open MeasureTheory
open MetaMathlibExt

private theorem isBounded_id_image_Ico (b : ℕ) :
    Bornology.IsBounded ((id : ℝ → ℝ) '' Set.Ico (0 : ℝ) (b : ℝ)) := by
  rw [Set.image_id]
  exact Metric.isBounded_Ico _ _

-- The digit decomposition applies to the identity function in base 10.
example : (∫ x in Set.Ico (0 : ℝ) 1, (10 : ℝ) * x
      ∂irwinMeasure 10 3 1 (by decide))
    = (1 / (10 : ℝ)) *
        (∑ a ∈ Finset.range 10,
          if a = 3 then 0 else
            ∫ x in Set.Ico (0 : ℝ) 1, ((a : ℝ) + x) ∂irwinMeasure 10 3 1 (by decide)) +
      (1 / (10 : ℝ)) *
        ∫ x in Set.Ico (0 : ℝ) 1, ((3 : ℝ) + x) ∂irwinMeasure 10 3 0 (by decide) := by
  have h := MetaMathlibExt.integral_irwinMeasure_succ 10 3 (by decide) (by decide) id
    measurable_id (isBounded_id_image_Ico 10) 1 le_rfl
  simpa using h

-- In base 2 the decomposition splits off the digit `0` at index 2.
example : (∫ x in Set.Ico (0 : ℝ) 1, (2 : ℝ) * x
      ∂irwinMeasure 2 0 2 (by decide))
    = (1 / (2 : ℝ)) *
        (∑ a ∈ Finset.range 2,
          if a = 0 then 0 else
            ∫ x in Set.Ico (0 : ℝ) 1, ((a : ℝ) + x) ∂irwinMeasure 2 0 2 (by decide)) +
      (1 / (2 : ℝ)) *
        ∫ x in Set.Ico (0 : ℝ) 1, ((0 : ℝ) + x) ∂irwinMeasure 2 0 1 (by decide) := by
  have h := MetaMathlibExt.integral_irwinMeasure_succ 2 0 (by decide) (by decide) id
    measurable_id (isBounded_id_image_Ico 2) 2 (by decide)
  simpa using h

-- In the binary case excluding `1`, only the unshifted fiber remains besides the empty string.
example (f : ℝ → ℝ) (hf : Measurable f)
    (hbounded : Bornology.IsBounded (f '' Set.Ico (0 : ℝ) 2)) :
    (∫ x in Set.Ico (0 : ℝ) 1, f (2 * x) ∂irwinMeasure 2 1 0 (by decide)) =
      f 0 + (1 / (2 : ℝ)) * ∫ x in Set.Ico (0 : ℝ) 1, f x ∂irwinMeasure 2 1 0 (by decide) := by
  simpa [Finset.sum_range_succ] using
    integral_irwinMeasure_zero 2 1 (by decide) (by decide) f hf hbounded

-- Excluding `0` instead keeps the fiber shifted by `1` and still adds the empty-string term.
example (f : ℝ → ℝ) (hf : Measurable f)
    (hbounded : Bornology.IsBounded (f '' Set.Ico (0 : ℝ) 2)) :
    (∫ x in Set.Ico (0 : ℝ) 1, f (2 * x) ∂irwinMeasure 2 0 0 (by decide)) =
      f 0 + (1 / (2 : ℝ)) * ∫ x in Set.Ico (0 : ℝ) 1, f (1 + x) ∂irwinMeasure 2 0 0 (by decide) := by
  simpa [Finset.sum_range_succ] using
    integral_irwinMeasure_zero 2 0 (by decide) (by decide) f hf hbounded

-- The left half keeps the index because its leading digit is 0, not the counted digit 1.
example (k : ℕ) (hk : 1 ≤ k) :
    (irwinMeasure 2 1 k (by decide) (Set.Ico 0 (1 / 2 : ℝ))).toReal = 1 := by
  have h := irwinMeasure_Ico_rescale_digit 2 1 (by decide) (by decide) 0 (by decide)
    0 1 le_rfl le_rfl k hk
  simp only [show (0 : ℕ) ≠ 1 by decide] at h
  rw [irwinMeasure_Ico_zero_one 2 1 (by decide) (by decide)] at h
  norm_num at h
  exact h

-- The right half lowers the index: its leading digit equals the counted digit.
private theorem binary_right_mass (k : ℕ) (hk : 1 ≤ k) :
    (irwinMeasure 2 1 k (by decide) (Set.Ico (1 / 2 : ℝ) 1)).toReal = 1 := by
  have h := irwinMeasure_Ico_rescale_digit 2 1 (by decide) (by decide) 1 (by decide)
    0 1 le_rfl le_rfl k hk
  rw [irwinMeasure_Ico_zero_one 2 1 (by decide) (by decide)] at h
  norm_num at h
  exact h

-- The independently computed masses are eventually 1, giving the predicted limit.
example : Filter.Tendsto
    (fun k : ℕ => (irwinMeasure 2 1 k (by decide) (Set.Ico (1 / 2 : ℝ) 1)).toReal)
    Filter.atTop (nhds 1) :=
  tendsto_const_nhds.congr'
    (Filter.eventually_atTop.2 ⟨1, fun k hk => (binary_right_mass k hk).symm⟩)

-- A client can use the exact grid statement on a union of three quarter cells.
example (k : ℕ) (hk : 2 ≤ k) :
    (irwinMeasure 2 1 k (by decide) (Set.Ico 0 (3 / 4 : ℝ))).toReal = 3 / 2 := by
  have h := (irwinMeasure_interval_convergence 2 1 (by decide) (by decide)).1 0 (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) 2 ⟨0, by norm_num⟩ ⟨3, by norm_num⟩ k hk
  norm_num at h
  exact h

end MathlibExtTest.NumberTheory.Digits.IrwinSeriesMeasuresIntegralIrwinMeasureSucc
