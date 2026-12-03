/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.UCB1.Regret

/-!
# Anytime regret bound for UCB1: tests

Two Bernoulli arms with means `3/4` and `1/4` satisfy the hypotheses, and the bound reads
`R_n ≤ 16 ln n + (1 + π² / 3) / 2`. With one arm and rewards in `[0, 1]`, the bound reads
`R_n ≤ 0`. With two arms, the first two plays of the UCB1 policy are arm `0` and then arm `1`,
whatever the history.
-/

namespace CSLibExtTest.MachineLearning.UCB1.Regret

open MeasureTheory ProbabilityTheory Real Finset Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.UCB1
open scoped ENNReal

/-- For `p ≤ 1`, the law on `ℝ` of a reward that is `1` with probability `p` and `0` otherwise
(`isProbabilityMeasure_bernoulliLaw`). In general it is the measure `p • δ₁ + (1 - p) • δ₀`, with
the truncated subtraction of `ℝ≥0∞`, of mass `p` when `p > 1`. -/
noncomputable def bernoulliLaw (p : ℝ≥0∞) : Measure ℝ :=
  p • Measure.dirac 1 + (1 - p) • Measure.dirac 0

theorem isProbabilityMeasure_bernoulliLaw {p : ℝ≥0∞} (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliLaw p) :=
  ⟨by simp [bernoulliLaw, add_tsub_cancel_of_le hp]⟩

theorem ae_mem_Icc_bernoulliLaw (p : ℝ≥0∞) : ∀ᵐ r ∂bernoulliLaw p, r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bernoulliLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _,
    Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _⟩

theorem integral_bernoulliLaw {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∫ r, r ∂bernoulliLaw p = p.toReal := by
  have h1 : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  rw [bernoulliLaw, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · simp
  · exact (integrable_dirac (by simp)).smul_measure h1
  · exact (integrable_dirac (by simp)).smul_measure (ENNReal.sub_ne_top ENNReal.one_ne_top)

/-- Two Bernoulli arms, with means `3/4` and `1/4`. -/
noncomputable def twoArms : StochasticBandit 2 where
  law j := bernoulliLaw (if j = 0 then 3 / 4 else 1 / 4)
  isProbabilityMeasure_law j := isProbabilityMeasure_bernoulliLaw (by
    split_ifs
    · exact ENNReal.div_le_of_le_mul (by norm_num)
    · exact ENNReal.div_le_of_le_mul (by norm_num))

theorem twoArms_mean (j : Fin 2) : twoArms.mean j = if j = 0 then 3 / 4 else 1 / 4 := by
  change ∫ x, x ∂bernoulliLaw (if j = 0 then 3 / 4 else 1 / 4) = _
  rw [integral_bernoulliLaw]
  · split_ifs <;> norm_num [ENNReal.toReal_div]
  · split_ifs
    · exact ENNReal.div_le_of_le_mul (by norm_num)
    · exact ENNReal.div_le_of_le_mul (by norm_num)

theorem twoArms_maxMean : twoArms.maxMean = 3 / 4 := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · fin_cases j <;> norm_num [twoArms_mean]
  · have h := twoArms.mean_le_maxMean 0
    rwa [twoArms_mean, ite_eq_left rfl] at h

/-- For the two Bernoulli arms, with gaps `0` and `1/2`, the regret of UCB1 after `n` plays is at
most `16 ln n + (1 + π² / 3) / 2`. -/
example (n : ℕ) : regret twoArms (ucb1Policy 2) n ≤ 16 * log n + (1 + π ^ 2 / 3) / 2 := by
  have hf : univ.filter (fun i : Fin 2 ↦ twoArms.mean i < twoArms.maxMean) = {1} := by
    ext j
    fin_cases j <;> norm_num [twoArms_mean, twoArms_maxMean]
  have h := regret_ucb1Policy_le twoArms (fun j ↦ ae_mem_Icc_bernoulliLaw _) n
  rw [hf, sum_singleton, Fin.sum_univ_two, twoArms_maxMean, twoArms_mean, twoArms_mean] at h
  norm_num at h
  linarith

/-- With one arm and rewards in `[0, 1]`, every gap is `0` and the bound reads `R_n ≤ 0`. -/
example (ν : StochasticBandit 1) (hν : ∀ j, ∀ᵐ r ∂ν.law j, r ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    regret ν (ucb1Policy 1) n ≤ 0 := by
  have hm : ∀ i, ν.mean i = ν.maxMean := fun i ↦ by
    obtain ⟨j, hj⟩ := ν.exists_mean_eq_maxMean
    rwa [Subsingleton.elim i j]
  simpa [hm] using regret_ucb1Policy_le ν hν n

/-- The first `K` plays of UCB1 are the arms in index order: with two arms, the first play is arm
`0` and the second arm `1`, whatever the history. -/
example (h : History 2 0) : (ucb1Policy 2).kernel 0 h = Measure.dirac 0 := by
  rw [ucb1Policy, Kernel.deterministic_apply, historyArm, dite_eq_left_of_eq_true (by simp)]
  rfl

example (h : History 2 1) : (ucb1Policy 2).kernel 1 h = Measure.dirac 1 := by
  rw [ucb1Policy, Kernel.deterministic_apply, historyArm, dite_eq_left_of_eq_true (by simp)]
  rfl

end CSLibExtTest.MachineLearning.UCB1.Regret
