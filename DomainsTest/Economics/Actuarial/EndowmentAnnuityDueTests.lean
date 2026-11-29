/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.EndowmentAnnuityDue
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-! # Deterministic lifetimes and endowment insurance -/

open Actuarial Finset MeasureTheory
open scoped NNReal

private noncomputable abbrev law : Measure Unit := Measure.dirac ()

private noncomputable def survival (t : ℝ≥0) (k : ℕ) : ℝ :=
  law.real {(_ : Unit) | (k : ℝ≥0) < t}

private noncomputable def termValue (t : ℝ≥0) (n : ℕ) (v : ℝ) : ℝ :=
  ∫ ω, ∑ k ∈ range n,
    {(_ : Unit) | (k : ℝ≥0) < t ∧ t ≤ ((k + 1 : ℕ) : ℝ≥0)}.indicator (fun _ ↦ v ^ (k + 1)) ω ∂law

private noncomputable def survivorValue (t : ℝ≥0) (n : ℕ) (v : ℝ) : ℝ :=
  ∫ ω, {(_ : Unit) | (n : ℝ≥0) < t}.indicator (fun _ ↦ v ^ n) ω ∂law

private noncomputable def dueValue (t : ℝ≥0) (n : ℕ) (v : ℝ) : ℝ :=
  lifeAnnuityValue law (range n) (fun k ↦ (k : ℝ≥0)) (fun _ ↦ 1) (fun k ↦ v ^ k) (fun _ ↦ t)

private theorem survival_eq (t : ℝ≥0) (k : ℕ) :
    survival t k = if (k : ℝ≥0) < t then 1 else 0 := by
  classical
  by_cases h : (k : ℝ≥0) < t <;> simp [survival, h]

private theorem dueValue_eq_sum (t : ℝ≥0) (n : ℕ) (v : ℝ) :
    dueValue t n v = ∑ k ∈ range n, v ^ k * survival t k := by
  simpa only [dueValue, survival, mul_one] using lifeAnnuityValue_eq_sum law (range n)
    (fun k ↦ (k : ℝ≥0)) (fun _ ↦ 1) (fun k ↦ v ^ k) (T := fun _ ↦ t) measurable_const

-- Death at maturity pays the end-of-year death benefit, but no survivor benefit.
example : termValue 1 1 (3 / 4) = 3 / 4 ∧ survivorValue 1 1 (3 / 4) = 0 ∧
    dueValue 1 1 (3 / 4) = 1 := by
  classical
  norm_num [termValue, survivorValue, dueValue_eq_sum, survival_eq, sum_range_succ,
    Set.indicator_apply]

-- Survival beyond maturity has the opposite payment pattern. The death benefit alone is wrong.
example : termValue 2 1 (3 / 4) = 0 ∧ survivorValue 2 1 (3 / 4) = 3 / 4 ∧
    dueValue 2 1 (3 / 4) = 1 ∧ termValue 2 1 (3 / 4) ≠ 1 - (1 - 3 / 4) * dueValue 2 1 (3 / 4) := by
  classical
  norm_num [termValue, survivorValue, dueValue_eq_sum, survival_eq, sum_range_succ,
    Set.indicator_apply]

-- A two-year term with death in year two discounts the endowment at date two,
-- and discounts only the second of the two annuity instalments.
example : termValue 2 2 (3 / 4) = 9 / 16 ∧ survivorValue 2 2 (3 / 4) = 0 ∧
    dueValue 2 2 (3 / 4) = 7 / 4 ∧
    termValue 2 2 (3 / 4) + survivorValue 2 2 (3 / 4) = 1 - (1 - 3 / 4) * dueValue 2 2 (3 / 4) := by
  classical
  norm_num [termValue, survivorValue, dueValue_eq_sum, survival_eq, sum_range_succ,
    Set.indicator_apply]

-- Independently evaluate the survival-probability formulas for the same two-year policy.
example :
    (∑ k ∈ range 2, (3 / 4 : ℝ) ^ (k + 1) * (survival 2 k - survival 2 (k + 1))) = 9 / 16 ∧
    (3 / 4 : ℝ) ^ 2 * survival 2 2 = 0 ∧
    (∑ k ∈ range 2, (3 / 4 : ℝ) ^ k * survival 2 k) = 7 / 4 := by
  norm_num [survival_eq, sum_range_succ]

-- With no years covered, only the undiscounted survivor payment remains.
example : termValue 1 0 (3 / 4) = 0 ∧ survivorValue 1 0 (3 / 4) = 1 ∧
    dueValue 1 0 (3 / 4) = 0 := by
  classical
  norm_num [termValue, survivorValue, dueValue_eq_sum, Set.indicator_apply]

-- No interest: the endowment pays one unit and the annuity counts the two surviving dates.
example : termValue 2 3 1 + survivorValue 2 3 1 = 1 ∧ dueValue 2 3 1 = 2 := by
  classical
  simp only [termValue, survivorValue, dueValue_eq_sum, survival_eq, integral_dirac,
    sum_range_succ, sum_range_zero, Set.indicator_apply, Set.mem_ofPred_eq]
  norm_num

-- A client obtains the identity and both insurance-value formulas from the public theorem.
example : termValue 2 1 (3 / 4) = (∑ k ∈ range 1, (3 / 4 : ℝ) ^ (k + 1) *
      (survival 2 k - survival 2 (k + 1))) ∧
    survivorValue 2 1 (3 / 4) = (3 / 4) ^ 1 * survival 2 1 ∧
    termValue 2 1 (3 / 4) + survivorValue 2 1 (3 / 4) = 1 - (1 - 3 / 4) * dueValue 2 1 (3 / 4) := by
  have h₀ : law.real {(_ : Unit) | (0 : ℝ≥0) < 2} = 1 := by
    simpa only [survival, Nat.cast_zero] using (show survival 2 0 = 1 by norm_num [survival_eq])
  obtain ⟨hA, hB, _, h⟩ :=
    endowment_annuityDue_identity law (T := fun _ ↦ 2) measurable_const 1 (3 / 4) (by norm_num) h₀
  exact ⟨hA, hB, h⟩
