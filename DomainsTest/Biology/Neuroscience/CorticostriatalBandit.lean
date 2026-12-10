/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.CorticostriatalBandit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli

/-! # Tests for sparse-sampling corticostriatal learning

The weights after a trial, the arm chosen from the samples, and the regret bound on a two-armed
Bernoulli bandit, the model of the source, whose hypotheses are checked.
-/

open MeasureTheory ProbabilityTheory unitInterval Real Cslib.MachineLearning.Bandit
  Domains.Biology.Neuroscience.CorticostriatalBandit

namespace DomainsTest.Biology.Neuroscience.CorticostriatalBandit

/- The Bernoulli bandit whose arm `a` pays `1` with probability `p a` and `0` otherwise. -/
noncomputable def bernoulliBandit {A : ℕ} (p : Fin A → I) : StochasticBandit A where
  law a := bernoulliMeasure (1 : ℝ) 0 (p a)
  isProbabilityMeasure_law _ := inferInstance

theorem mean_bernoulliBandit {A : ℕ} (p : Fin A → I) (a : Fin A) :
    (bernoulliBandit p).mean a = p a := by
  simp [StochasticBandit.mean, bernoulliBandit, integral_bernoulliMeasure]

theorem mem_Icc_bernoulliBandit {A : ℕ} (p : Fin A → I) (a : Fin A) :
    ∀ᵐ x ∂(bernoulliBandit p).law a, x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem (p a) measurableSet_Icc.compl
    (by simp) (by simp)

/- After one trial of arm `0` with reward `r`, the weights of arm `0` are halfway between their
initial value and `r`, and those of arm `1` are unchanged. -/
example (V : Fin 2 → Fin 3 → ℝ) (r : ℝ) (m : Fin 3) :
    weight (fun n ↦ 1 / (1 + (n : ℝ))) V 1 (fun _ ↦ (0, r)) 0 m = (V 0 m + r) / 2 := by
  rw [weight_eq]
  norm_num [pullCount]

example (V : Fin 2 → Fin 3 → ℝ) (r : ℝ) (m : Fin 3) :
    weight (fun n ↦ 1 / (1 + (n : ℝ))) V 1 (fun _ ↦ (0, r)) 1 m = V 1 m := by
  rw [weight_eq]
  norm_num [pullCount]

/- After two trials of arm `0` with rewards `r₁` and `r₂`, each weight `v` of arm `0` is
`(v + r₁ + r₂) / 3`, the update with `η(1) = 1/2` followed by the update with `η(2) = 1/3`. -/
example (V : Fin 2 → Fin 3 → ℝ) (r₁ r₂ : ℝ) (m : Fin 3) :
    weight (fun n ↦ 1 / (1 + (n : ℝ))) V 2 ![(0, r₁), (0, r₂)] 0 m = (V 0 m + r₁ + r₂) / 3 := by
  have hcount : pullCount (0 : Fin 2) (![(0, r₁), (0, r₂)] : History 2 2) = 2 := by
    rw [pullCount, Finset.filter_true_of_mem fun t _ ↦ by fin_cases t <;> rfl]
    rfl
  rw [weight_eq, hcount, Fin.sum_univ_two]
  norm_num
  ring

/- The arm with the larger sample is chosen. -/
example : argmaxArm (![0, 1] : Fin 2 → ℝ) = 1 :=
  argmaxArm_eq_of_forall_lt fun b hb ↦ by
    fin_cases b
    · simp
    · exact absurd rfl hb

/- The two-armed Bernoulli bandit with means `3/4` and `1/4` satisfies the hypotheses of the regret
bound with `Δ = 1/2`, `D = 1`, `M = 4` weights per arm and `T = 8` trials. -/
noncomputable def p : Fin 2 → I :=
  ![⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩]

theorem gaps_p (a : Fin 2) (ha : a ≠ 0) :
    1 / 2 ≤ (bernoulliBandit p).mean 0 - (bernoulliBandit p).mean a ∧
      (bernoulliBandit p).mean 0 - (bernoulliBandit p).mean a ≤ 1 * (1 / 2) := by
  fin_cases a
  · exact absurd rfl ha
  · change 1 / 2 ≤ (bernoulliBandit p).mean 0 - (bernoulliBandit p).mean 1 ∧
      (bernoulliBandit p).mean 0 - (bernoulliBandit p).mean 1 ≤ 1 * (1 / 2)
    rw [mean_bernoulliBandit, mean_bernoulliBandit]
    norm_num [p]

/- With `T = 8` trials, `2 A T D Δ² log T = 8 log 8 ≥ e`, and the explicit bound holds. -/
example : regret (bernoulliBandit p)
      (policy (M := 4) (fun n ↦ 1 / (1 + n)) fun _ m ↦
        16 * log (2 * 2 * 8 * 1 * (1 / 2) ^ 2 * log 8) / (1 / 2) * (m + 1) / 4) 8 ≤
      √(324 * 2 * 8 * 1 * log (2 * 2 * 8 * 1 * (1 / 2) ^ 2 * log 8)) := by
  have h := regret_le (M := 4) (bernoulliBandit p) (mem_Icc_bernoulliBandit p) 0
    (Δ := 1 / 2) (D := 1) (by norm_num) (fun a ha ↦ (gaps_p a ha).1) (fun a ha ↦ (gaps_p a ha).2)
    8
  have hT : exp 1 ≤ 2 * ((2 : ℕ) : ℝ) * ((8 : ℕ) : ℝ) * 1 * (1 / 2) ^ 2 * log ((8 : ℕ) : ℝ) := by
    have h8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
      norm_num
    have h2 := log_two_gt_d9
    have he := exp_one_lt_d9
    push_cast
    rw [h8]
    nlinarith
  exact_mod_cast h.1 hT

/- With `T = 2` trials, `2 A T D Δ² log T = 2 log 2 < e`: the explicit bound is not claimed, but the
bound `18 √(D (2 + log₂ D)) √(A T log (A T))` holds for every `T`. -/
example : regret (bernoulliBandit p)
      (policy (M := 4) (fun n ↦ 1 / (1 + n)) fun _ m ↦
        16 * log (2 * 2 * 2 * 1 * (1 / 2) ^ 2 * log 2) / (1 / 2) * (m + 1) / 4) 2 ≤
      18 * √(1 * (2 + logb 2 1)) * √(2 * 2 * log (2 * 2)) := by
  have h := regret_le (M := 4) (bernoulliBandit p) (mem_Icc_bernoulliBandit p) 0
    (Δ := 1 / 2) (D := 1) (by norm_num) (fun a ha ↦ (gaps_p a ha).1) (fun a ha ↦ (gaps_p a ha).2)
    2
  exact_mod_cast h.2

end DomainsTest.Biology.Neuroscience.CorticostriatalBandit
