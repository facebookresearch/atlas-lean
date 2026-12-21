/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonMixtureIdentification
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Structural zeros, arbitrary truncation, and marked counts -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonMixture Set
open scoped ENNReal NNReal ProbabilityTheory
namespace MathlibExtTest.Probability.PoissonMixtureIdentification

private abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev halfZero := bernoulliMeasure (0 : ℝ≥0) 2 half
private abbrev pureTwo := Measure.dirac (2 : ℝ≥0)

private lemma cond_two : cond halfZero (Ioi 0) = pureTwo ∧ cond pureTwo (Ioi 0) = pureTwo := by
  classical
  have pos : (2 : ℝ≥0) ∈ Ioi 0 := by exact zero_lt_two
  have notpos : (0 : ℝ≥0) ∉ Ioi 0 := lt_irrefl _
  have h (s : Set ℝ≥0) (hs : MeasurableSet s) (b : 2 ∈ s) :
      (cond halfZero (Ioi 0)) s = 1 := by
    rw [cond_apply measurableSet_Ioi, bernoulliMeasure_apply _ measurableSet_Ioi,
      bernoulliMeasure_apply _ (measurableSet_Ioi.inter hs)]
    simp only [pos, notpos, mem_inter_iff, b, and_true, false_and, ite_false, ite_true]
    apply ENNReal.inv_mul_cancel _ ENNReal.coe_ne_top
    apply ENNReal.coe_ne_zero.2; apply NNReal.coe_ne_zero.1; norm_num [half, unitInterval.symm]
  constructor
  · ext s hs; by_cases b : 2 ∈ s
    · rw [h s hs b, Measure.dirac_apply_of_mem b]
    · rw [cond_apply measurableSet_Ioi, bernoulliMeasure_apply _ (measurableSet_Ioi.inter hs)]
      simp [notpos, b, Measure.dirac_apply' _ hs]
  · ext s hs; rw [cond_apply measurableSet_Ioi]
    by_cases h : 2 ∈ s <;> simp [Measure.dirac_apply' _ hs, pos, h, indicator]

private lemma survives (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (hμ : μ (Ioi 0) ≠ 0)
    (k : ℕ) (hk : 0 < k) : (μ.bind poissonMeasure) (Ici k) ≠ 0 := by
  intro e; have h := (restrict_bind_poisson_eq_iff μ 0 hk).1
    (by simp [Measure.restrict_eq_zero, e])
  exact hμ (Measure.restrict_eq_zero.1 (by simpa using h))

-- The pure rate 2 and the mixture (δ₀+δ₂)/2 give the same *normalized* law above every
-- positive cutoff, yet their raw count tails differ for all those cutoffs.
example (k : ℕ) (hk : 0 < k) :
    cond (halfZero.bind poissonMeasure) (Ici k) = cond (pureTwo.bind poissonMeasure) (Ici k) ∧
    (halfZero.bind poissonMeasure).restrict (Ici k) ≠
      (pureTwo.bind poissonMeasure).restrict (Ici k) := by
  have p : (2 : ℝ≥0) ∈ Ioi 0 := zero_lt_two
  have hp : halfZero (Ioi 0) ≠ 0 := by
    rw [bernoulliMeasure_apply _ measurableSet_Ioi]; simp only [mem_Ioi, lt_irrefl, ite_false,
      show (0:ℝ≥0) < 2 by norm_num, ite_true]
    apply ENNReal.coe_ne_zero.2; apply NNReal.coe_ne_zero.1; norm_num [half, unitInterval.symm]
  refine ⟨(cond_bind_poisson_eq_iff _ _ hk (survives _ hp k hk) (survives _ (by simp [p]) k hk)).2
    (cond_two.1.trans cond_two.2.symm), fun h ↦ ?_⟩
  have m := congrArg (fun ρ : Measure ℝ≥0 ↦ ρ.real {0}) (eq_of_restrict_bind_poisson_eq _ _ hk h)
  norm_num [halfZero, pureTwo, bernoulliMeasure_real_apply, half, measureReal_def] at m

-- Direct kernel computation, independent of identification: every positive count mass is halved.
example (j : ℕ) (hj : 0 < j) : (halfZero.bind poissonMeasure).real {j} =
    (pureTwo.bind poissonMeasure).real {j} / 2 := by
  have atom (μ : Measure ℝ≥0) : (μ.bind poissonMeasure).real {j} =
      ∫ r, (poissonMeasure r).real {j} ∂μ := by
    have meas : Measurable (fun r : ℝ≥0 ↦ poissonMeasure r {j}) :=
      poissonMeasureKernel.measurable_coe (measurableSet_singleton j)
    rw [measureReal_def, Measure.bind_apply (measurableSet_singleton _)
      measurable_poissonMeasure.aemeasurable]
    exact (integral_toReal (μ := μ) meas.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)).symm
  rw [atom, atom, integral_bernoulliMeasure, pureTwo, integral_dirac]
  simp [poissonMeasure_real_singleton, hj.ne', smul_eq_mul]; ring

-- Same marks and same rate marginals do not imply equal marked counts: a different assignment
-- of the two positive rates to the two marks is detected even after all counts below 3 are lost.
example : let μ := bernoulliMeasure ((false, 1) : Bool × ℝ≥0) (true, 2) half
    let ν := bernoulliMeasure ((false, 2) : Bool × ℝ≥0) (true, 1) half
    (μ.bind ((Kernel.id : Kernel Bool Bool).parallelComp poissonMeasureKernel)).restrict
      (Prod.snd ⁻¹' Ici 3) ≠
    (ν.bind ((Kernel.id : Kernel Bool Bool).parallelComp poissonMeasureKernel)).restrict
      (Prod.snd ⁻¹' Ici 3) := by
  intro μ ν h
  classical
  have e := (restrict_marked_poisson_eq_iff μ ν (by decide : 0 < 3)).1 h
  let s : Set (Bool × ℝ≥0) := {(false, 1)}
  have inter : s ∩ (Prod.snd ⁻¹' Ioi 0) = s :=
    inter_eq_left.2 (singleton_subset_iff.2 (by norm_num))
  have m := congrArg (fun ρ : Measure (Bool × ℝ≥0) ↦ ρ s) e
  change μ.restrict _ s = ν.restrict _ s at m
  have ms : MeasurableSet s := measurableSet_singleton _
  rw [Measure.restrict_apply ms, Measure.restrict_apply ms, inter] at m
  rw [show μ s = (unitInterval.toNNReal half : ℝ≥0∞) by simp [μ, s],
    show ν s = 0 by norm_num [ν, s, bernoulliMeasure_apply]] at m
  have eq := ENNReal.coe_eq_zero.1 m; have bad := congrArg ((↑) : ℝ≥0 → ℝ) eq
  norm_num [half] at bad

end MathlibExtTest.Probability.PoissonMixtureIdentification
