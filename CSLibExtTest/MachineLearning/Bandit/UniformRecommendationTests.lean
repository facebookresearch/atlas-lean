/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.UniformRecommendation
import all CSLibExtTest.MachineLearning.UCB.RegretBoundTests

public section

open Cslib.MachineLearning.Bandit ProbabilityTheory MeasureTheory Finset

namespace CSLibExtTest.MachineLearning.Bandit.UniformRecommendation

-- A complete and a partially completed cycle; no remainder observation is discarded.
example : ∀ i : Fin 3, uniformPulls 6 i = 2 := by decide
example : uniformPulls 8 (0 : Fin 3) = 3 ∧ uniformPulls 8 (1 : Fin 3) = 3 ∧
    uniformPulls 8 (2 : Fin 3) = 2 := by decide

-- With one arm even an arbitrary reward stack leads to the same decision.
example (X : ℕ → Fin 1 → ℝ) (n : ℕ) : uniformRecommendation n X = 0 := Subsingleton.elim _ _

-- Multiple optimal arms do not count as incorrect recommendations.
example {ν : StochasticBandit 2} (h : ν.mean 0 = ν.mean 1) (n : ℕ) :
    (Cslib.MachineLearning.UCB.stackLaw ν).real
      {X | 0 < ν.maxMean - ν.mean (uniformRecommendation n X)} = 0 := by
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  have hall (i : Fin 2) : ν.mean i = ν.maxMean := by
    rw [← ha]
    fin_cases i <;> fin_cases a <;> simp_all
  simp [hall]

-- Two unit-variance Gaussian arms with respective means one and zero.
open CSLibExtTest.MachineLearning.UCB

example (n : ℕ) (hn : 2 ≤ n) :
    ∫ X, twoArms.maxMean - twoArms.mean (uniformRecommendation n X)
        ∂Cslib.MachineLearning.UCB.stackLaw twoArms ≤ Real.exp (-((n / 2 : ℕ) : ℝ) / 4) := by
  refine (integral_gap_uniformRecommendation_le (hasSubgaussianMGF_gaussianBandit ![1, 0]) hn
    le_rfl).trans (le_of_eq ?_)
  simp only [maxMean_twoArms, mean_gaussianBandit, sum_filter, Fin.sum_univ_two]
  norm_num

example (n : ℕ) (hn : 2 ≤ n) :
    (Cslib.MachineLearning.UCB.stackLaw twoArms).real
        {X | 0 < twoArms.maxMean - twoArms.mean (uniformRecommendation n X)} ≤
      Real.exp (-((n / 2 : ℕ) : ℝ) / 4) := by
  refine (measureReal_uniformRecommendation_suboptimal (hasSubgaussianMGF_gaussianBandit ![1, 0])
    hn).trans (le_of_eq ?_)
  simp only [maxMean_twoArms, mean_gaussianBandit, sum_filter, Fin.sum_univ_two]
  norm_num

-- The same nonzero-gap bounds under the observed-history law of the actual policy.
example (n : ℕ) (hn : 2 ≤ n) :
    ∫ H, twoArms.maxMean - twoArms.mean (historyRecommendation n H)
        ∂canonicalLaw twoArms uniformPolicy n ≤ Real.exp (-((n / 2 : ℕ) : ℝ) / 4) := by
  refine (integral_gap_historyRecommendation_le (hasSubgaussianMGF_gaussianBandit ![1, 0]) hn
    le_rfl).trans (le_of_eq ?_)
  simp only [maxMean_twoArms, mean_gaussianBandit, sum_filter, Fin.sum_univ_two]
  norm_num

example (n : ℕ) (hn : 2 ≤ n) :
    (canonicalLaw twoArms uniformPolicy n).real
        {H | 0 < twoArms.maxMean - twoArms.mean (historyRecommendation n H)} ≤
      Real.exp (-((n / 2 : ℕ) : ℝ) / 4) := by
  refine (measureReal_historyRecommendation_suboptimal_le (hasSubgaussianMGF_gaussianBandit ![1, 0])
    hn).trans (le_of_eq ?_)
  simp only [maxMean_twoArms, mean_gaussianBandit, sum_filter, Fin.sum_univ_two]
  norm_num

-- In a partially completed second cycle the middle arm gets two of the five pulls.
example (X : ℕ → Fin 3 → ℝ) : pullCount (1 : Fin 3)
    (detRun (fun t _ ↦ ⟨t % 3, Nat.mod_lt _ (by decide)⟩) X 5) = 2 := by
  simpa [uniformPulls] using pullCount_uniformRun X (1 : Fin 3) 5

-- The event of recommending the higher-index arm is measurable in the two observed rounds.
example : MeasurableSet {h : History 2 2 | historyRecommendation 2 h = 1} :=
  measurable_historyRecommendation (k := 2) 2 (measurableSet_singleton (1 : Fin 2))

-- Both arms were sampled and have the same positive score: their least index wins the tie.
/-- After two equal positive observations, the empirical maximizer is arm zero. -/
theorem tie_two : uniformRecommendation 2 (fun _ (_ : Fin 2) ↦ (3 : ℝ)) = 0 := by
  let f (i : Fin 2) := Cslib.MachineLearning.UCB.empMean (fun _ ↦ (3 : ℝ)) (uniformPulls 2 i)
  have hf (i : Fin 2) : f i = 3 := by
    fin_cases i <;> norm_num [f, uniformPulls, Cslib.MachineLearning.UCB.empMean, sum_range_succ]
  have idx : (List.finRange 2).idxOf (0 : Fin 2) = 0 := by decide
  have h : (List.finRange 2).argmax f = some 0 := List.argmax_eq_some_iff.mpr
    ⟨List.mem_finRange _, fun i _ ↦ by simp only [hf, le_refl],
      fun i _ _ ↦ idx ▸ Nat.zero_le _⟩
  change ((List.finRange 2).argmax f).getD 0 = 0
  rw [h]; rfl

-- The history-side bridge on an actual two-round cyclic run gives that same tie decision.
example : historyRecommendation 2 (detRun (fun t _ ↦ ⟨t % 2, Nat.mod_lt _ (by decide)⟩)
    (fun _ (_ : Fin 2) ↦ (3 : ℝ)) 2) = 0 :=
  (historyRecommendation_detRun 2 _).trans tie_two

end CSLibExtTest.MachineLearning.Bandit.UniformRecommendation
