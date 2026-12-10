/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.Regret

open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.GaussianCommitComparison

namespace CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison

-- Equal infinite indices on the empty history use the lower-index tie rule.
example (T : ℕ) : ucbStarArm T (default : History 2 0) = 0 := by
  simp [ucbStarArm, horizonIndex, pullCount]

-- A previously unseen arm is selected even if the first reward is arbitrarily high.
example (T : ℕ) (r : ℝ) : ucbStarArm T (fun _ : Fin 1 ↦ ((0 : Fin 2), r)) = 1 := by
  let h : History 2 1 := fun _ ↦ (0, r)
  have h₀ : pullCount 0 h = 1 := by simp [h, pullCount]
  have h₁ : pullCount 1 h = 0 := by simp [h, pullCount]
  change ucbStarArm T h = 1
  have ht : horizonIndex T h 1 = ⊤ := by simp only [horizonIndex, h₁, ↓reduceIte]
  have hf : horizonIndex T h 0 < ⊤ := by
    simp only [horizonIndex, h₀, Nat.one_ne_zero, ↓reduceIte]
    exact EReal.coe_lt_top _
  simp [ucbStarArm, ht, hf.not_ge]

-- A unit gap gives coefficient two, independent of which arm has the larger labeled mean.
example (ν : StochasticBandit 2)
    (hν : ∀ i, ν.law i = ProbabilityTheory.gaussianReal (![0, 1] i) 1) :
    Filter.limsup (fun T : ℕ ↦ regret ν (ucbStar T) T / Real.log T) Filter.atTop ≤ 2 := by
  simpa using limsup_regret_ucbStar_div_log ![0, 1] (by norm_num) ν hν

end CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison
