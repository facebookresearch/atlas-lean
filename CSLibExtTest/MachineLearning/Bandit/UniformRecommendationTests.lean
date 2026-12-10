/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.UniformRecommendation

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

end CSLibExtTest.MachineLearning.Bandit.UniformRecommendation
