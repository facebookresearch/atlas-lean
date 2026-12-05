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
* Families of reward laws on two arms with no σ-algebra: the arms of `twoArmLaws`, both of mean
  `1/2`, give a weakly Lipschitz mean-payoff function for every dissimilarity; arms paying `1` and
  `0` do not, for the zero dissimilarity.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open MeasureTheory unitInterval Cslib.MachineLearning.OptimisticOptimization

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

/-- The two arms of `twoArmLaws`, of mean `1/2`, which are no Markov kernel, give a weakly Lipschitz
mean-payoff function for every dissimilarity. -/
example (ℓ : Dissimilarity TwoArms) : IsWeaklyLipschitz twoArmLaws ℓ := by
  intro x y
  simp [bestMeanPayoff, meanPayoff_twoArmLaws, ℓ.nonneg]

/-- The zero dissimilarity on two arms. -/
def zeroDissimilarityTwoArms : Dissimilarity TwoArms := ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩

/-- Two arms paying `1` and `0`. -/
noncomputable def oneZeroLaws : TwoArms → Measure I
  | .first => Measure.dirac 1
  | .second => Measure.dirac 0

/-- Arms paying `1` and `0` do not give a weakly Lipschitz mean-payoff function for the zero
dissimilarity: at `x` the first arm and `y` the second, the left side is `1` and the right side
is `0`. -/
example : ¬ IsWeaklyLipschitz oneZeroLaws zeroDissimilarityTwoArms := by
  intro h
  have h₁ : meanPayoff oneZeroLaws .first = 1 := by simp [meanPayoff, oneZeroLaws]
  have h₀ : meanPayoff oneZeroLaws .second = 0 := by simp [meanPayoff, oneZeroLaws]
  have hle : ∀ a, meanPayoff oneZeroLaws a ≤ 1 := by
    intro a
    cases a
    · rw [h₁]
    · rw [h₀]; norm_num
  have hstar : bestMeanPayoff oneZeroLaws = 1 :=
    le_antisymm (ciSup_le hle) (h₁ ▸ le_ciSup ⟨1, by rintro _ ⟨a, rfl⟩; exact hle a⟩ TwoArms.first)
  have h1 := h .first .second
  norm_num [hstar, h₁, h₀, zeroDissimilarityTwoArms] at h1

end CSLibExtTest.MachineLearning.OptimisticOptimization
