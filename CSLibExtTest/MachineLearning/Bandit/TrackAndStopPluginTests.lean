/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.TrackAndStopPlugin

open Cslib.MachineLearning.Bandit ProbabilityTheory MeasureTheory

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopPluginTests

-- Even if the supplied allocation always favors arm one, tied/unobserved and boundary
-- empirical vectors must not be passed to the optimizer on the open parameter space.
example (W : BernoulliIdentificationInstance 2 → PMF (Fin 2)) :
    BernoulliIdentificationInstance.completeAllocation W (fun _ ↦ (0 : ℝ)) = PMF.pure 0 := by
  apply Function.extend_apply'
  rintro ⟨μ,hμ⟩
  have h := congrFun hμ 0
  exact (μ.interior 0).1.ne' h

example (W : BernoulliIdentificationInstance 2 → PMF (Fin 2)) :
    BernoulliIdentificationInstance.completeAllocation W (fun _ ↦ (1/2 : ℝ)) = PMF.pure 0 := by
  apply Function.extend_apply'
  rintro ⟨μ,hμ⟩
  have hi : ∃ i : Fin 2, i ≠ μ.best := exists_ne _
  obtain ⟨i,hi⟩ := hi
  have hlt : (μ.prob i : ℝ) < (μ.prob μ.best : ℝ) := μ.uniqueBest i hi
  simp only [lt_self_iff_false, show (μ.prob i : ℝ) = 1/2 from congrFun hμ i,
    show (μ.prob μ.best : ℝ) = 1/2 from congrFun hμ μ.best] at hlt

-- On every separated two-arm Bernoulli instance, both arms eventually have a strictly
-- positive sample fraction, not just unbounded sample counts.
example (μ : BernoulliIdentificationInstance 2) (a : Fin 2) :
    ∀ᵐ ω ∂trajectoryLaw μ.bandit (BernoulliIdentificationInstance.optimalTrackingPolicy 2),
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in Filter.atTop,
        c ≤ (pullCount a (Trajectory.prefix t ω) : ℝ) / t := by
  have hp := ENNReal.toReal_pos (μ.optimalAllocation_pos a).ne' (μ.optimalAllocation.apply_ne_top a)
  filter_upwards [μ.ae_proportions_tendsto_optimalAllocation] with ω hω
  exact ⟨_, half_pos hp, (hω a).eventually_const_le (half_lt_self hp)⟩

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopPluginTests
