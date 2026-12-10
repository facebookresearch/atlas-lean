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

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopTrackingTests

-- The target assigns all traffic to arm one, but arm zero has just one of sixteen pulls.
example : dTrackingArm 16 ![1,15] (PMF.pure (1 : Fin 2)) = 0 := by
  let x := dTrackingArm 16 ![1,15] (PMF.pure (1 : Fin 2))
  have h16 : Real.sqrt 16 = 4 := by
    have e : (16 : ℝ) = 4 ^ 2 := by norm_num
    rw [e, Real.sqrt_sq (by norm_num)]
  have hx : (![1,15] : Fin 2 → ℕ) x ≤ 1 :=
    dTrackingArm_min_of_forced 16 ![1,15] (PMF.pure 1) ⟨(0 : Fin 2), by norm_num [h16]⟩ 0
  change x = 0
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) x with h0 | h1
  · exact h0
  · norm_num [h1] at hx

-- Once both arms clear the threshold, the same target draws its most underallocated arm.
example : dTrackingArm 4 ![3,1] (PMF.pure (1 : Fin 2)) = 1 := by
  let x := dTrackingArm 4 ![3,1] (PMF.pure (1 : Fin 2))
  have h4 : Real.sqrt 4 = 2 := by
    have e : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [e, Real.sqrt_sq (by norm_num)]
  have h := dTrackingArm_max_of_unforced 4 (![3,1] : Fin 2 → ℕ) (PMF.pure 1)
    (by rw [not_exists]; intro b; fin_cases b <;> norm_num [h4]) 1
  change x = 1
  change _ ≤ (4 : ℝ) * (PMF.pure (1 : Fin 2) x).toReal - (![3,1] : Fin 2 → ℕ) x at h
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) x with h0 | h1
  · norm_num [h0] at h
  · exact h1

-- Zero limiting target weight does not imply that the arm has finitely many pulls.
example (ν : StochasticBandit 2) :
    let w := fun (n : ℕ) (_ : History 2 n) ↦ PMF.pure (1 : Fin 2)
    let hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal := fun n a ↦ by
      dsimp only [w]; exact measurable_const
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw),
      Tendsto (fun n ↦ pullCount 0 (Trajectory.prefix n ω)) atTop atTop ∧
      Tendsto (fun n ↦ (pullCount 0 (Trajectory.prefix n ω) : ℝ) / n) atTop (𝓝 0) := by
  intro w hw
  have cmp := ae_dTracking_proportions_tendsto ν w hw (PMF.pure 1)
    (ae_of_all _ fun _ _ ↦ tendsto_const_nhds)
  filter_upwards [ae_dTracking_pullCount_atTop ν w hw, cmp] with ω hn hf
  exact ⟨hn 0, by simpa using hf 0⟩

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopTrackingTests
