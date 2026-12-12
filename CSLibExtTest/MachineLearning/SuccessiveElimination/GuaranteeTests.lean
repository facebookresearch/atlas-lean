/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SuccessiveElimination.Guarantee
import all CSLibExtTest.MachineLearning.Bandit.CanonicalModelBernoulliTests
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fixed-confidence selection in a Bernoulli A/B experiment

At success probabilities $1/4$ and $3/4$ and failure probability $1/4$, the inferior-arm cutoff is
$2485$ samples and the total budget is $4970$. The four tests separate the stack and history laws,
the general and two-arm theorems, and the sampling horizon from the post-stopping budget.
-/

open MeasureTheory ProbabilityTheory unitInterval Finset
open Cslib.MachineLearning Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.SuccessiveElimination
open CSLibExtTest.MachineLearning.Bandit.Bernoulli

namespace CSLibExtTest.MachineLearning.SuccessiveElimination

private theorem mean_conversion (p : Fin 2 → I) (i : Fin 2) : (bernoulliBandit p).mean i = p i := by
  change ∫ y, y ∂bernoulliMeasure (1 : ℝ) 0 (p i) = _
  rw [integral_bernoulliMeasure]
  simp

private theorem support_conversion (p : Fin 2 → I) (i : Fin 2) :
    ∀ᵐ y ∂(bernoulliBandit p).law i, y ∈ Set.Icc (0 : ℝ) 1 := by
  change ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 (p i), y ∈ Set.Icc (0 : ℝ) 1
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl (by simp) (by simp)

-- At confidence 95%, for arbitrary separated conversion rates the better arm is recommended.
example (p : Fin 2 → I) (hp : (p 0 : ℝ) < p 1) :
    let B := 2 * gapCutoff ((p 1 : ℝ) - p 0) 2 (1 / 20)
    let r := radius 2 (1 / 20)
    19 / 20 ≤ (canonicalLaw (bernoulliBandit p) (sePolicy r) B).real
      {h | IsStopped r h ∧ seArm r h = 1 ∧ seSamples r h ≤ B} := by
  have hstrict : (bernoulliBandit p).mean 0 < (bernoulliBandit p).mean 1 := by
    simpa only [mean_conversion] using hp
  let B := 2 * gapCutoff ((p 1 : ℝ) - p 0) 2 (1 / 20)
  have h := one_sub_le_measureReal_stopped_best_two_arms (bernoulliBandit p) (δ := 1 / 20)
    (by norm_num) (by norm_num) (support_conversion p) hstrict B (by simp [B, mean_conversion])
  simpa only [mean_conversion, show 1 - (1 / 20 : ℝ) = 19 / 20 by norm_num] using h

private noncomputable def rates : Fin 2 → I :=
  ![⟨1 / 4, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩]

private noncomputable abbrev trial := bernoulliBandit rates

private theorem trial_gap : trial.mean 1 - trial.mean 0 = 1 / 2 := by
  rw [mean_conversion, mean_conversion]
  norm_num [rates]

private theorem unique_best (i : Fin 2) (hi : i ≠ 1) : trial.mean i < trial.mean 1 := by
  fin_cases i
  · change trial.mean 0 < trial.mean 1
    linarith [trial_gap]
  · exact (hi rfl).elim

private theorem exact_cutoff : gapCutoff (trial.mean 1 - trial.mean 0) 2 (1 / 4) = 2485 := by
  rw [trial_gap, gapCutoff, Nat.ceil_eq_iff (by norm_num)]
  have hlog : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  norm_num [hlog]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

-- The general stack theorem bounds the number of inferior pulls even beyond its cutoff.
example : ∃ E : Set (ℕ → Fin 2 → ℝ), MeasurableSet E ∧ 3 / 4 ≤ (UCB.stackLaw trial).real E ∧
    ∀ x ∈ E, armSamplesThrough (fun t i ↦ UCB.empMean (fun m ↦ x m i) t)
      (radius 2 (1 / 4)) 3000 0 ≤ 2485 := by
  obtain ⟨E, hE, hP, h⟩ := exists_event_successiveElimination trial (δ := 1 / 4)
    (by norm_num) (by norm_num) (support_conversion rates) 1 unique_best
  refine ⟨E, hE, by norm_num at hP ⊢; exact hP, fun x hx ↦ ?_⟩
  simpa only [exact_cutoff] using ((h x hx).2.1 0 (by decide)).2 3000

-- The two-arm stack theorem identifies arm 1 at the calculated cutoff.
example : ∃ E : Set (ℕ → Fin 2 → ℝ), MeasurableSet E ∧ 3 / 4 ≤ (UCB.stackLaw trial).real E ∧
    ∀ x ∈ E, active (fun t i ↦ UCB.empMean (fun m ↦ x m i) t)
      (radius 2 (1 / 4)) 2485 = {1} := by
  obtain ⟨E, hE, hP, h⟩ := exists_event_two_arms trial (δ := 1 / 4) (by norm_num) (by norm_num)
    (support_conversion rates) (unique_best 0 (by decide))
  refine ⟨E, hE, by norm_num at hP ⊢; exact hP, fun x hx ↦ ?_⟩
  simpa only [exact_cutoff] using (h x hx).2.1

-- At a later observation horizon, the experiment still uses at most 4970 actual samples.
example : 3 / 4 ≤ (canonicalLaw trial (sePolicy (radius 2 (1 / 4))) 5000).real
    {h | IsStopped (radius 2 (1 / 4)) h ∧ seArm (radius 2 (1 / 4)) h = 1 ∧
      seSamples (radius 2 (1 / 4)) h ≤ 4970} := by
  have he : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have h := one_sub_le_measureReal_stopped_best trial (δ := 1 / 4) (by norm_num) (by norm_num)
    (support_conversion rates) 1 unique_best 5000 (by norm_num [he, exact_cutoff])
  norm_num [he, exact_cutoff] at h ⊢
  exact h

-- The specialized canonical-law theorem also holds at the budget itself, not just after padding.
example : 3 / 4 ≤ (canonicalLaw trial (sePolicy (radius 2 (1 / 4))) 4970).real
    {h | IsStopped (radius 2 (1 / 4)) h ∧ seArm (radius 2 (1 / 4)) h = 1 ∧
      seSamples (radius 2 (1 / 4)) h ≤ 4970} := by
  have h := one_sub_le_measureReal_stopped_best_two_arms trial (δ := 1 / 4)
    (by norm_num) (by norm_num) (support_conversion rates) (unique_best 0 (by decide))
    4970 (by norm_num [exact_cutoff])
  norm_num [exact_cutoff] at h ⊢
  exact h

end CSLibExtTest.MachineLearning.SuccessiveElimination
