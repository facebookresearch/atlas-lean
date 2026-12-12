/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopEstimates
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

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
example :
    let ν := diracBandit ![4,9]
    let w : ∀ n, History 2 n → PMF (Fin 2) := fun (n : ℕ) (_ : History 2 n) ↦ PMF.pure (1 : Fin 2)
    let hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal := fun n a ↦ by
      dsimp only [w]; exact measurable_const
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw),
      Tendsto (fun n ↦ pullCount 0 (Trajectory.prefix n ω)) atTop atTop ∧
      Tendsto (fun n ↦ (pullCount 0 (Trajectory.prefix n ω) : ℝ) / n) atTop (𝓝 0) := by
  intro ν w hw
  have cmp := ae_dTracking_proportions_tendsto ν w hw (PMF.pure 1)
    (ae_of_all _ fun _ _ ↦ tendsto_const_nhds)
  filter_upwards [ae_dTracking_pullCount_atTop ν w hw, cmp] with ω hn hf
  exact ⟨hn 0, by simpa using hf 0⟩

-- A measurable, concrete history-to-arm map and its selected count at a positive horizon.
example : Measurable fun h : History 2 16 ↦
    dTrackingArm 16 (fun a ↦ pullCount a h) (PMF.pure (1 : Fin 2)) :=
  measurable_dTrackingArm (fun _ _ ↦ PMF.pure 1) (fun _ _ ↦ measurable_const) 16

example :
    let N : Fin 2 → ℕ := ![1,15]
    let i := dTrackingArm 16 N (PMF.pure (1 : Fin 2))
    (N i : ℝ) ≤ max (Real.sqrt 16) (16 * (PMF.pure (1 : Fin 2) i).toReal) := by
  intro N i
  exact dTrackingArm_count_le 16 N (PMF.pure 1) (by simp [N, Fin.sum_univ_two])

example : Measurable fun h : History 2 3 ↦ empiricalArmMeans h (1 : Fin 2) :=
  (measurable_pi_apply _).comp (measurable_empiricalArmMeans 3)

-- On the deterministic two-reward instance the estimates converge to four and nine, and the
-- zero-target arm is forced to have at least two pulls by trial sixteen.
private noncomputable def constantOne (n : ℕ) (_ : History 2 n) : PMF (Fin 2) := PMF.pure 1
private lemma constantOneMeas (n : ℕ) (a : Fin 2) :
    Measurable fun h : History 2 n ↦ (constantOne n h a).toReal := by
  unfold constantOne; exact measurable_const

example : ∀ᵐ ω ∂trajectoryLaw (diracBandit ![4,9]) (dTrackingPolicy constantOne constantOneMeas),
    (2 : ℝ) ≤ pullCount 0 (Trajectory.prefix 16 ω) ∧
      Tendsto (fun t ↦ empiricalArmMeans (Trajectory.prefix t ω) 1) atTop (𝓝 9) := by
  have hm : (diracBandit ![4,9]).HasFiniteMeans := fun _ ↦ integrable_dirac (by simp)
  have hμ : (diracBandit ![4,9]).mean 1 = 9 := by simp [StochasticBandit.mean, diracBandit]
  have hs : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  filter_upwards [ae_dTracking_sqrt_le_pullCount (diracBandit ![4,9]) constantOne constantOneMeas,
    ae_dTracking_empiricalArmMeans_tendsto _ hm constantOne constantOneMeas] with ω hf he
  refine ⟨?_, by simpa [hμ] using he 1⟩
  have h := hf 16 0
  norm_num [hs] at h
  exact_mod_cast h

-- Constant plug-in allocation is continuous everywhere, so its target arm gets limiting
-- fraction one even though the sampler is required to keep exploring the other arm.
example : ∀ᵐ ω ∂trajectoryLaw (diracBandit ![4,9]) (dTrackingPolicy constantOne constantOneMeas),
    Tendsto (fun t ↦ (pullCount 1 (Trajectory.prefix t ω) : ℝ) / t) atTop (𝓝 1) := by
  have h := ae_dTracking_plugin_proportions_tendsto (diracBandit ![4,9])
    (fun _ ↦ integrable_dirac (by simp)) (fun _ ↦ PMF.pure (1 : Fin 2))
    (fun _ ↦ measurable_const) (fun _ ↦ continuousAt_const)
  filter_upwards [h] with ω hω; simpa using hω 1

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopTrackingTests
