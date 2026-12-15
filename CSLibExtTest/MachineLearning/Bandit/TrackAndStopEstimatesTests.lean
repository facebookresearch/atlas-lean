/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopEstimates

open Cslib.MachineLearning.Bandit ProbabilityTheory MeasureTheory Filter
open scoped Topology

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopEstimatesTests

/-- Two rounds on two arms: arm `0` twice, with rewards `1` and `3`. -/
noncomputable def h2 : History 2 2 := ![(0, 1), (0, 3)]

-- The drawn arm gets the mean of its rewards; the never-drawn arm gets the value `0`.
example : empiricalArmMeans h2 0 = 2 ∧ empiricalArmMeans h2 1 = 0 := by
  have c0 : pullCount 0 h2 = 2 := by decide
  have c1 : pullCount 1 h2 = 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [empiricalArmMeans, c0]
    norm_num [Cslib.MachineLearning.UCB.rewardSum, h2, Fin.sum_univ_two]
  · rw [empiricalArmMeans, c1]
    simp

/-- A bandit with finite means: both arms pay `0` surely. -/
noncomputable def zeroBandit : StochasticBandit 2 where
  law _ := Measure.dirac 0
  isProbabilityMeasure_law _ := inferInstance

/-- The two zero-paying arms have integrable rewards. -/
private theorem zeroBandit_hasFiniteMeans : zeroBandit.HasFiniteMeans := fun _ ↦
  integrable_dirac (by simp)

-- The empirical means converge for a concrete bandit and constant targets.
example : ∀ᵐ ω ∂trajectoryLaw zeroBandit (dTrackingPolicy (k := 2) (fun _ _ ↦ PMF.pure 0)
      (fun _ _ ↦ measurable_const)), ∀ a,
      Tendsto (fun n ↦ empiricalArmMeans (Trajectory.prefix n ω) a) atTop
        (𝓝 (zeroBandit.mean a)) :=
  ae_dTracking_empiricalArmMeans_tendsto zeroBandit zeroBandit_hasFiniteMeans _ _

-- The plug-in theorem applies to a concrete bandit and a constant allocation map.
example : ∀ᵐ ω ∂trajectoryLaw zeroBandit (dTrackingPolicy
      (fun _ h ↦ (fun _ : Fin 2 → ℝ ↦ PMF.pure (1 : Fin 2)) (empiricalArmMeans h))
      (fun n a ↦ (measurable_const (a := ((PMF.pure (1 : Fin 2)) a).toReal)).comp
        (measurable_empiricalArmMeans n))), ∀ a,
      Tendsto (fun n ↦ (pullCount a (Trajectory.prefix n ω) : ℝ) / n) atTop
        (𝓝 ((PMF.pure (1 : Fin 2)) a).toReal) :=
  ae_dTracking_plugin_proportions_tendsto zeroBandit zeroBandit_hasFiniteMeans
    (fun _ ↦ PMF.pure (1 : Fin 2)) (fun _ ↦ measurable_const) (fun _ ↦ continuousAt_const)

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopEstimatesTests
