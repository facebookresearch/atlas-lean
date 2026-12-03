/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RandomizedTruthfulness
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.RandomizedTruthfulness

open MathlibExt.GameTheory.MechanismDesign
open RandomizedMechanism
open scoped NNReal ENNReal

private abbrev Rule := (Unit → Bool) → Unit × ℝ

private def fixedPayment : Rule := fun _ ↦ ((), 2)

private def reportPayment : Rule := fun r ↦ ((), if r () then 3 else 0)

-- A high type values the object at 5 regardless of what it reports.
private def utility (_ : Unit) (t : Bool) (o : Unit × ℝ) : ℝ :=
  (if t then 5 else 1) - o.2

example : IsUniversallyTruthful (PMF.pure fixedPayment) utility := by
  rw [isUniversallyTruthful_pure_iff]
  intro i θ t
  exact le_rfl

example : IsTruthfulInExpectation (PMF.pure fixedPayment) utility := by
  rw [isTruthfulInExpectation_pure_iff]
  intro i θ t
  exact le_rfl

private theorem reportPayment_not_dsic : ¬ IsDominantStrategyIncentiveCompatible
    utility reportPayment := by
  intro h
  have h' := h () (fun _ ↦ true) false
  norm_num [utility, reportPayment] at h'

example : ¬ IsUniversallyTruthful (PMF.pure reportPayment) utility := by
  simpa using reportPayment_not_dsic

example : ¬ IsTruthfulInExpectation (PMF.pure reportPayment) utility := by
  simpa using reportPayment_not_dsic

-- After the high agent reports false, its true value is still 5, not the low type's value 1.
example : HasExpectedUtility (PMF.pure reportPayment) utility () true (fun _ ↦ false) 5 := by
  norm_num [utility, reportPayment]

example : ¬ HasExpectedUtility (PMF.pure reportPayment) utility () true (fun _ ↦ false) 1 := by
  norm_num [utility, reportPayment]

private theorem fixed_ne_report : fixedPayment ≠ reportPayment := by
  intro h
  have h' := congrArg (fun f : Rule ↦ (f (fun _ ↦ false)).2) h
  norm_num [fixedPayment, reportPayment] at h'

private noncomputable def rules : Finset Rule := by
  classical
  exact {fixedPayment, reportPayment}

private noncomputable def mass (f : Rule) : ℝ≥0 := by
  classical
  exact if f = fixedPayment then 3 / 4 else if f = reportPayment then 1 / 4 else 0

private theorem mass_of_notMem (f : Rule) (hf : f ∉ rules) : mass f = 0 := by
  classical
  simp only [rules, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
  simp [mass, hf.1, hf.2]

private noncomputable def lottery : RandomizedMechanism (fun _ : Unit ↦ Bool) (Unit × ℝ) := by
  classical
  refine PMF.ofFinset (fun f ↦ (mass f : ℝ≥0∞)) rules ?_ ?_
  · rw [rules, Finset.sum_insert (by simp [fixed_ne_report]), Finset.sum_singleton]
    simp only [mass, ite_true, ite_eq_right fixed_ne_report.symm]
    rw [← ENNReal.coe_add]
    norm_num
  · intro f hf
    simp [mass_of_notMem f hf]

private theorem lottery_apply (f : Rule) : lottery f = (mass f : ℝ≥0∞) := rfl

-- Both rules have positive probability; this is not a point mass.
example : fixedPayment ∈ lottery.support := by
  rw [PMF.mem_support_iff, lottery_apply]
  norm_num [mass]

-- With utility independent of the outcome, both support-wise and expected comparisons tie.
example : lottery.IsUniversallyTruthful (fun _ _ _ ↦ 0) := by
  intro _ _ _ _ _
  exact le_rfl

example : lottery.IsTruthfulInExpectation (fun _ _ _ ↦ 0) := by
  intro _ _ _
  exact ⟨0, 0, by simp [HasExpectedUtility], by simp [HasExpectedUtility], le_rfl⟩

-- The distorting rule has positive probability, so the lottery is not universally truthful.
example : ¬ lottery.IsUniversallyTruthful utility := by
  intro h
  apply reportPayment_not_dsic
  apply h reportPayment
  rw [PMF.mem_support_iff, lottery_apply]
  norm_num [mass, fixed_ne_report.symm]

private theorem lottery_expectation (t : Bool) (r : Unit → Bool) :
    lottery.HasExpectedUtility utility () t r
      ((3 / 4 : ℝ) * utility () t (fixedPayment r) + (1 / 4 : ℝ) * utility () t (reportPayment r)) := by
  classical
  rw [HasExpectedUtility]
  let terms (f : Rule) := (lottery f).toReal * utility () t (f r)
  have h : HasSum terms (∑ f ∈ rules, terms f) :=
    hasSum_sum_of_ne_finset_zero (fun f hf ↦ by simp [terms, lottery_apply, mass_of_notMem f hf])
  rw [rules, Finset.sum_insert (by simp [fixed_ne_report]), Finset.sum_singleton] at h
  simpa [terms, lottery_apply, mass, fixed_ne_report.symm] using h

-- The high agent receives 3 with probability 3/4 and 5 with probability 1/4 after lying.
private theorem lieExpectation : lottery.HasExpectedUtility utility () true (fun _ ↦ false)
    (7 / 2) := by
  convert lottery_expectation true (fun _ ↦ false) using 1
  norm_num [utility, fixedPayment, reportPayment]

private theorem truthExpectation : lottery.HasExpectedUtility utility () true (fun _ ↦ true)
    (11 / 4) := by
  convert lottery_expectation true (fun _ ↦ true) using 1
  norm_num [utility, fixedPayment, reportPayment]

example : ¬ lottery.IsTruthfulInExpectation utility := by
  intro h
  obtain ⟨e₁, e₂, h₁, h₂, hle⟩ := h () (fun _ ↦ true) false
  have hr : Function.update (fun _ : Unit ↦ true) () false = fun _ ↦ false := by
    funext i
    cases i
    simp
  rw [hr] at h₁
  have he₁ : e₁ = 7 / 2 := HasSum.unique h₁ lieExpectation
  have he₂ : e₂ = 11 / 4 := HasSum.unique h₂ truthExpectation
  norm_num [he₁, he₂] at hle

-- An undefined expectation cannot satisfy the truthfulness condition by defaulting to zero.
example (m : RandomizedMechanism (fun _ : Unit ↦ Bool) (Unit × ℝ))
    (h : ¬ Summable (fun f : Rule ↦ (m f).toReal * utility () true (f (fun _ ↦ true)))) :
    ¬ m.IsTruthfulInExpectation utility := by
  intro hm
  obtain ⟨_, e, _, he, _⟩ := hm () (fun _ ↦ true) true
  exact h ⟨e, he⟩

-- A deviation can have undefined expectation even if all truthful expectations exist.
private def typeDependentUtility (_ : Unit) (t : Bool) (o : Unit × ℝ) : ℝ :=
  if t then -o.2 else 0

example (m : RandomizedMechanism (fun _ : Unit ↦ Bool) (Unit × ℝ))
    (h : ¬ Summable (fun f : Rule ↦
      (m f).toReal * typeDependentUtility () true (f (fun _ ↦ false)))) :
    ¬ m.IsTruthfulInExpectation typeDependentUtility := by
  intro hm
  obtain ⟨e, _, hdev, _, _⟩ := hm () (fun _ ↦ true) false
  have hr : Function.update (fun _ : Unit ↦ true) () false = fun _ ↦ false := by
    funext i
    cases i
    simp
  rw [hr] at hdev
  exact h ⟨e, hdev⟩

end MathlibExtTest.GameTheory.MechanismDesign.RandomizedTruthfulness
