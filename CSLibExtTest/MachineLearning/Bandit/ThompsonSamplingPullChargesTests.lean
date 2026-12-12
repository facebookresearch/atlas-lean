/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPullCharges

/-!
# Counting charges at adaptive Bernoulli pulls: tests

Checks of the charge identities and bounds: zero costs, a fixed fee per pull, and a charge only
after one earlier success in one earlier trial, for every environment and policy; and, on the
Bernoulli bandit with success probabilities `1 / 2` and `2 / 3` under the policy that always pulls
arm `0`, the expected pull counts `2` and `0`, a weight of `3` per pull with expected total `6`,
and the bound `1 / 2` on the charge after one earlier success of arm `0`.
-/

set_option linter.privateModule false

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit Finset
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonSamplingPullCharges

-- Empty horizons carry no charges; zero costs never require positivity of the success chance.
example {k : ℕ} (ν : StochasticBandit k) (π : Policy k) (T : ℕ) (i : Fin k) (p : unitInterval)
    (hp : (ν.law i).real {1} = p) :
    (∑ t : Fin T, ∫⁻ h, (0 : ℝ≥0∞) * (π.kernel t h) {i} ∂canonicalLaw ν π t) ≤ 0 := by
  simpa only [zero_mul, lintegral_zero, sum_const_zero] using
    sum_lintegral_success_cost_le_binomial ν π T i p hp (fun _ _ ↦ 0)

-- A fixed fee per pull recovers the horizon upper bound for every randomized policy.
example {k : ℕ} (ν : StochasticBandit k) (π : Policy k) (T : ℕ) (i : Fin k) (p : unitInterval)
    (hp : (ν.law i).real {1} = p) :
    (∑ t : Fin T, ∫⁻ h, (π.kernel t h) {i} ∂canonicalLaw ν π t) ≤ T := by
  simpa using sum_lintegral_success_cost_le_binomial ν π T i p hp (fun _ _ ↦ 1)

-- Charge one only on a pull after exactly one earlier success in one earlier trial.
example {k : ℕ} (ν : StochasticBandit k) (π : Policy k) (i : Fin k) (p : unitInterval)
    (hp : (ν.law i).real {1} = p) :
    (∑ t : Fin 2, ∫⁻ h, (if pullCount i h = 1 ∧ successCount i h = 1 then 1 else 0) *
        (π.kernel t h) {i} ∂canonicalLaw ν π t) ≤ ENNReal.ofReal (p : ℝ) := by
  let g (n s : ℕ) : ℝ≥0∞ := if n = 1 ∧ s = 1 then 1 else 0
  refine (sum_lintegral_success_cost_le_binomial ν π 2 i p hp g).trans_eq ?_
  have hg : g 1 = ({1} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) := by
    ext s; simp [g, Set.indicator_apply]
  rw [sum_range_succ, sum_range_succ, sum_range_zero, hg, lintegral_indicator_one
    (measurableSet_singleton _), binomial_singleton]
  simp [g]

/-! ## A concrete Bernoulli bandit and policy -/

/-- The success probabilities `1 / 2` and `2 / 3` of the two arms. -/
noncomputable def par : Fin 2 → unitInterval :=
  ![⟨1 / 2, Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩,
    ⟨2 / 3, Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩]

/-- The Bernoulli bandit whose arms pay `1` with probabilities `1 / 2` and `2 / 3`. -/
noncomputable abbrev bern : StochasticBandit 2 := bernoulliEnvironment fun j ↦ (par j : ℝ)

/-- The policy that always pulls arm `0`. -/
noncomputable def pullZero : Policy 2 :=
  ⟨fun t ↦ Kernel.const (History 2 t) (Measure.dirac 0), fun _ ↦ inferInstance⟩

theorem pullZero_kernel_zero (t : ℕ) (h : History 2 t) : pullZero.kernel t h {0} = 1 := by
  rw [show pullZero.kernel t h = Measure.dirac 0 from rfl,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

theorem pullZero_kernel_one (t : ℕ) (h : History 2 t) : pullZero.kernel t h {1} = 0 := by
  rw [show pullZero.kernel t h = Measure.dirac 0 from rfl,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

-- Over two rounds, arm `0` is pulled twice in expectation and arm `1` never.
example : ∫⁻ h, (pullCount 0 h : ℝ≥0∞) ∂canonicalLaw bern pullZero 2 = 2 ∧
    ∫⁻ h, (pullCount 1 h : ℝ≥0∞) ∂canonicalLaw bern pullZero 2 = 0 := by
  rw [lintegral_pullCount_eq_sum_policy_singleton, lintegral_pullCount_eq_sum_policy_singleton]
  simp [pullZero_kernel_zero, pullZero_kernel_one]

-- A predictable weight `3` before every round: the weighted conditional chances of arm `0` over two
-- rounds sum to `6`, so the expected weight paid at the rounds where arm `0` is played is `6`.
example : ∫⁻ h, ∑ t : Fin 2, (if (h t).1 = 0 then (3 : ℝ≥0∞) else 0)
    ∂canonicalLaw bern pullZero 2 = 6 := by
  have h := sum_lintegral_policy_weight_eq_selected bern pullZero (T := 2) 0
    (fun _ _ ↦ (3 : ℝ≥0∞)) (fun _ ↦ measurable_const)
  refine h.symm.trans ?_
  norm_num [pullZero_kernel_zero]

-- The charge `1` at a pull of arm `0` after one earlier success in one earlier trial has
-- expected total at most `1 / 2`, the success probability of arm `0`.
example :
    (∑ t : Fin 2, ∫⁻ h, (if pullCount 0 h = 1 ∧ successCount 0 h = 1 then 1 else 0) *
        (pullZero.kernel t h) {0} ∂canonicalLaw bern pullZero t) ≤ ENNReal.ofReal (1 / 2) := by
  let g (n s : ℕ) : ℝ≥0∞ := if n = 1 ∧ s = 1 then 1 else 0
  have hp : (bern.law 0).real {1} = (par 0 : ℝ) := bernoulliEnvironment_real_success par 0
  refine (sum_lintegral_success_cost_le_binomial bern pullZero 2 0 (par 0) hp g).trans_eq ?_
  have hg : g 1 = ({1} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) := by
    ext s; simp [g, Set.indicator_apply]
  rw [sum_range_succ, sum_range_succ, sum_range_zero, hg, lintegral_indicator_one
    (measurableSet_singleton _), binomial_singleton]
  simp [g, par]

end CSLibExtTest.MachineLearning.Bandit.ThompsonSamplingPullCharges
