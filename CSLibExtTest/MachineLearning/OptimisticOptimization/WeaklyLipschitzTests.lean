/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.WeaklyLipschitz
import CSLibExtTest.MachineLearning.OptimisticOptimization.NoisyEvaluationsTests

/-!
# Weakly Lipschitz mean-payoff functions tests

* Rewards that always equal `1/2` have a constant mean-payoff function, which is weakly Lipschitz
  with respect to every dissimilarity.
* On `X = [0, 1]`, the mean-payoff function `x ↦ x` of the reward `x` is weakly Lipschitz with
  respect to `|x - y|`, and not with respect to the zero dissimilarity: at `x = 1` and `y = 0`, the
  left side is `1` and the right side is `0`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open unitInterval Cslib.MachineLearning.OptimisticOptimization

/-- A constant mean-payoff function is weakly Lipschitz with respect to every dissimilarity. -/
example {X : Type*} [MeasurableSpace X] [Nonempty X] (ℓ : Dissimilarity X) :
    IsWeaklyLipschitz (halfRewards X) ℓ := by
  intro x y
  simp [bestMeanPayoff, meanPayoff, halfRewards, ℓ.nonneg]

/-- The dissimilarity `|x - y|` on `[0, 1]`. -/
noncomputable def absDissimilarity : Dissimilarity I :=
  ⟨fun x y ↦ |(x : ℝ) - y|, fun _ _ ↦ abs_nonneg _, fun _ ↦ by simp⟩

/-- The zero dissimilarity on `[0, 1]`. -/
def zeroDissimilarity : Dissimilarity I := ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩

/-- The mean-payoff function `x ↦ x` is weakly Lipschitz with respect to `|x - y|`. -/
example : IsWeaklyLipschitz identityRewards absDissimilarity :=
  IsWeaklyLipschitz.of_abs_sub_le fun x y ↦ by
    simp [meanPayoff_identityRewards, absDissimilarity]

/-- The mean-payoff function `x ↦ x` is not weakly Lipschitz with respect to the zero
dissimilarity. -/
example : ¬ IsWeaklyLipschitz identityRewards zeroDissimilarity := by
  intro h
  have h1 := h 1 0
  have hstar : bestMeanPayoff identityRewards = 1 :=
    le_antisymm (bestMeanPayoff_mem_Icc identityRewards).2
      (by simpa [meanPayoff_identityRewards] using meanPayoff_le_bestMeanPayoff identityRewards 1)
  norm_num [hstar, meanPayoff_identityRewards, zeroDissimilarity] at h1

end CSLibExtTest.MachineLearning.OptimisticOptimization
