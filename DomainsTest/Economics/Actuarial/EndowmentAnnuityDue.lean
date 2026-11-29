/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.EndowmentAnnuityDue
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-! # Deterministic lifetimes and endowment insurance -/

open Actuarial Finset MeasureTheory ProbabilityTheory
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

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev mixedLaw := bernoulliMeasure true false half
private noncomputable abbrev discount : ℝ := 3 / 4

-- The two outcomes die at dates 1 and 3, respectively.
private def mixedLifetime : Bool → ℝ≥0 | true => 1 | false => 3

private noncomputable def mixedSurvival (k : ℕ) : ℝ :=
  mixedLaw.real {ω | (k : ℝ≥0) < mixedLifetime ω}

private noncomputable def mixedDeathValue : ℝ :=
  ∫ ω, ∑ k ∈ range 2,
    {x | (k : ℝ≥0) < mixedLifetime x ∧ mixedLifetime x ≤ ((k + 1 : ℕ) : ℝ≥0)}.indicator
      (fun _ ↦ discount ^ (k + 1)) ω ∂mixedLaw

private noncomputable def mixedMaturityValue : ℝ :=
  ∫ ω, {x | (2 : ℝ≥0) < mixedLifetime x}.indicator (fun _ ↦ discount ^ 2) ω ∂mixedLaw

private noncomputable def mixedDueValue : ℝ :=
  lifeAnnuityValue mixedLaw (range 2) (fun k ↦ (k : ℝ≥0)) (fun _ ↦ 1)
    (fun k ↦ discount ^ k) mixedLifetime

private theorem mixedSurvival_values :
    mixedSurvival 0 = 1 ∧ mixedSurvival 1 = 1 / 2 ∧ mixedSurvival 2 = 1 / 2 := by
  classical
  norm_num [mixedSurvival, mixedLaw, bernoulliMeasure_real_apply, MeasurableSet.of_discrete,
    mixedLifetime, half]

-- Price the benefits independently: the early death earns (1/2)(3/4), the survivor
-- earns (1/2)(3/4)^2, and the annuity earns 1 at date zero and (1/2)(3/4) at date one.
private theorem mixedValues :
    mixedDeathValue = 3 / 8 ∧ mixedMaturityValue = 9 / 32 ∧ mixedDueValue = 11 / 8 := by
  classical
  obtain ⟨h₀, h₁, _⟩ := mixedSurvival_values
  have hDue : mixedDueValue = ∑ k ∈ range 2, discount ^ k * mixedSurvival k := by
    simpa only [mixedDueValue, mixedSurvival, mul_one] using lifeAnnuityValue_eq_sum mixedLaw
      (range 2) (fun k ↦ (k : ℝ≥0)) (fun _ ↦ 1) (fun k ↦ discount ^ k) Measurable.of_discrete
  refine ⟨?_, ?_, ?_⟩
  · norm_num [mixedDeathValue, mixedLaw, integral_bernoulliMeasure, sum_range_succ,
      Set.indicator_apply, mixedLifetime, half, smul_eq_mul]
  · norm_num [mixedMaturityValue, mixedLaw, integral_bernoulliMeasure, Set.indicator_apply,
      mixedLifetime, half, smul_eq_mul]
  · rw [hDue]
    norm_num [sum_range_succ, h₀, h₁]

private theorem mixedIdentityValues : mixedDeathValue + mixedMaturityValue = 21 / 32 ∧
    1 - (1 - discount) * mixedDueValue = 21 / 32 := by
  obtain ⟨hA, hB, ha⟩ := mixedValues
  norm_num [hA, hB, ha]

-- Check each of the four theorem conclusions against the independent calculations.
example :
    (∑ k ∈ range 2, discount ^ (k + 1) * (mixedSurvival k - mixedSurvival (k + 1))) = 3 / 8 ∧
    discount ^ 2 * mixedSurvival 2 = 9 / 32 ∧
    (∑ k ∈ range 2, discount ^ k * mixedSurvival k) = 11 / 8 ∧
    mixedDeathValue + mixedMaturityValue = 21 / 32 := by
  have h₀ : mixedLaw.real {ω | (0 : ℝ≥0) < mixedLifetime ω} = 1 := by
    simpa only [mixedSurvival, Nat.cast_zero] using mixedSurvival_values.1
  obtain ⟨hA, hB, ha, h⟩ := endowment_annuityDue_identity mixedLaw (T := mixedLifetime)
    Measurable.of_discrete 2 discount (by norm_num) h₀
  obtain ⟨hA', hB', ha'⟩ := mixedValues
  exact ⟨hA.symm.trans hA', hB.symm.trans hB', ha.symm.trans ha', h.trans mixedIdentityValues.2⟩
