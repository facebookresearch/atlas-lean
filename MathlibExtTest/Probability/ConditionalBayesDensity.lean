/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConditionalBayesDensity
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic

/-! # A one-sided change of measure and the choice of conditional version -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace MathlibExtTest.Probability.ConditionalBayesDensity

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev P := bernoulliMeasure true false half
private noncomputable abbrev Q := Measure.dirac true
private def payoff (b : Bool) : ℝ := if b then -2 else 5
private noncomputable abbrev D := fun b ↦ (Q.rnDeriv P b).toReal

private lemma mass_pos (b : Bool) : 0 < P {b} := by
  cases b <;> norm_num [P, half, bernoulliMeasure_apply, unitInterval.toNNReal,
    unitInterval.symm]
  all_goals exact ENNReal.coe_pos.mpr (show (0 : ℝ) < 1 / 2 by norm_num)

private lemma ac : Q ≪ P := by
  intro s hs
  by_cases h : true ∈ s
  · have hle := measure_mono (μ := P) (singleton_subset_iff.mpr h)
    exact ((mass_pos true).not_ge (hle.trans_eq hs)).elim
  · simp [Q, Measure.dirac_apply' _ (.of_discrete : MeasurableSet s), h]

private lemma raw_version : Q[payoff | ⊥] = fun _ ↦ (-2 : ℝ) := by
  rw [condExp_bot, integral_dirac]; rfl

private lemma density_mean : P[D | ⊥] = fun _ ↦ (1 : ℝ) := by
  rw [condExp_bot]; simp [D, Measure.integral_toReal_rnDeriv ac]

-- Without observing the toss, the signed price is -2 on both atoms under P. The payoff
-- itself is a valid augmented version under Q, but substituting it would give 5 at false.
example :
    (P[D * payoff | ⊥] =ᵐ[P] fun _ ↦ (-2 : ℝ)) ∧
    (payoff =ᵐ[Q.completion] Q.completion[payoff | eventuallyMeasurableSpace ⊥ (ae Q)]) ∧
    ¬ (P[D * payoff | ⊥] =ᵐ[P] P[D | ⊥] * payoff) := by
  have h := condExp_bayes_density (⊥ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
    ac (measurable_of_finite payoff) (integrable_dirac (by simp)) 0
  change _ ∧ (Q[payoff | ⊥] =ᵐ[Q.completion] _) ∧
    (P[D * payoff | ⊥] =ᵐ[P] P[D | ⊥] * Q[payoff | ⊥]) at h
  rw [raw_version, density_mean] at h
  have hp : P[D * payoff | ⊥] =ᵐ[P] fun _ ↦ (-2 : ℝ) := by
    simpa only [Pi.mul_def, one_mul] using h.2.2
  refine ⟨hp, ?_, ?_⟩
  · apply EventuallyEq.trans _ h.2.1
    change payoff =ᵐ[Measure.dirac true] fun _ ↦ (-2 : ℝ)
    simp [ae_dirac_eq, payoff, Filter.EventuallyEq]
  · intro hbad; rw [density_mean] at hbad
    have he := ae_iff_of_countable.1 (hp.symm.trans hbad) false (mass_pos false).ne'
    norm_num [payoff, Pi.mul_apply] at he

-- At full information the density vanishes on the discarded atom and doubles on the other.
example : let m := (inferInstance : MeasurableSpace Bool)
    (P[D | m] false = 0 ∧ P[D | m] true = 2) ∧
    (P[D * payoff | m] false = 0 ∧ P[D * payoff | m] true = -4) := by
  intro m
  have hm (b : Bool) : P.real {b} = 1 / 2 := by
    cases b <;> norm_num [P, half, bernoulliMeasure_real_apply]
  have hd (b : Bool) : P.real {b} * D b = Q.real {b} := by
    simpa only [integral_singleton, smul_eq_mul] using Measure.setIntegral_toReal_rnDeriv ac {b}
  have hdF := hd false; have hdT := hd true
  rw [hm] at hdF hdT
  norm_num [Q, measureReal_def] at hdF hdT
  have hf : D false = 0 := by linarith
  have ht : D true = 2 := by linarith
  have h := condExp_bayes_density (Filtration.const (ι := ℕ) m le_rfl) ac
    (measurable_of_finite payoff) (integrable_dirac (by simp)) 0
  have hbayes : P[D * payoff | m] =ᵐ[P] P[D | m] * Q[payoff | m] := h.2.2
  have hd0 : P[D | m] = D := condExp_of_stronglyMeasurable le_rfl
    (measurable_of_finite D).stronglyMeasurable Measure.integrable_toReal_rnDeriv
  have hy : Q[payoff | m] = payoff := condExp_of_stronglyMeasurable le_rfl
    (measurable_of_finite payoff).stronglyMeasurable (integrable_dirac (by simp))
  rw [hd0, hy] at hbayes
  have hfalse := ae_iff_of_countable.1 hbayes false (mass_pos false).ne'
  have htrue := ae_iff_of_countable.1 hbayes true (mass_pos true).ne'
  refine ⟨by simpa only [hd0] using And.intro hf ht, ?_⟩
  norm_num [Pi.mul_apply, hf, ht, payoff] at hfalse htrue
  exact ⟨hfalse, htrue⟩

end MathlibExtTest.Probability.ConditionalBayesDensity
