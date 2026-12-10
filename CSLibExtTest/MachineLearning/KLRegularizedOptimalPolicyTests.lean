/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import Mathlib.Tactic

/-!
# Tests for the optimal policy of KL-regularized reward maximization

* One prompt, two responses, the uniform reference policy, `β = 1` and the rewards `0` and
  `log 3`: the tilted policy gives the second response probability `3/4`.
* With the zero reward, the tilted policy is the reference policy.
* Adding a function of the prompt to the reward leaves the tilted policy unchanged.
* The tilted policy maximizes the KL-regularized reward objective, and a response distribution
  that charges a response the reference policy does not charge has objective `-∞`.
-/

open Cslib.MachineLearning Cslib.MachineLearning.KLRegularizedReward

namespace CSLibExtTest.MachineLearning.KLRegularizedOptimalPolicy

/-! ### A concrete tilted policy -/

private noncomputable def r3 : Unit × Fin 2 → ℝ := fun p => if p.2 = 1 then Real.log 3 else 0

private noncomputable def uniform2 : Unit → PMF (Fin 2) := fun _ =>
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private theorem uniform2_toReal (y : Fin 2) : (uniform2 () y).toReal = 2⁻¹ := by
  simp [uniform2, PMF.ofFintype_apply]

example : partitionFunction r3 uniform2 1 () = 2 := by
  simp only [partitionFunction, Fin.sum_univ_two, uniform2_toReal, r3]
  norm_num [Real.exp_log]

example : (optimalPolicy r3 uniform2 1 () 1).toReal = 3 / 4 := by
  rw [optimalPolicy_toReal]
  simp only [partitionFunction, Fin.sum_univ_two, uniform2_toReal, r3]
  norm_num [Real.exp_log]

/-! ### General properties -/

variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem sum_toReal (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

-- With the zero reward, `Z(x) = 1` and the tilted policy is the reference policy.
example (πref : X → PMF Y) (β : ℝ) : optimalPolicy (fun _ => 0) πref β = πref := by
  funext x
  ext y
  have hZ : partitionFunction (fun _ => 0) πref β x = 1 := by
    simp [partitionFunction, sum_toReal]
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [optimalPolicy_toReal, hZ]
  simp

-- Shifting the reward by a function of the prompt leaves the tilted policy unchanged.
example (r : X × Y → ℝ) (c : X → ℝ) (πref : X → PMF Y) (β : ℝ) :
    optimalPolicy (fun p => r p + c p.1) πref β = optimalPolicy r πref β :=
  optimalPolicy_eq_of_rewardSetoid (rewardSetoid_apply.2 ⟨c, fun x y => by ring⟩) πref β

-- The tilted policy maximizes the KL-regularized reward objective.
example (ρ : PMF X) (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) :
    IsMaxOn (objective ρ r πref β) Set.univ (optimalPolicy r πref β) :=
  ((optimalPolicy_spec ρ r πref hβ).2.2.2.2.2.2.1 _).2 fun _ _ => rfl

-- At one prompt, a point mass on a response the reference policy does not charge has objective
-- `-∞`, and the tilted policy does not charge that response.
example (ρ : PMF X) (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X) (y : Y)
    (hy : πref x y = 0) :
    promptObjective r πref β x (PMF.pure y) = ⊥ ∧ optimalPolicy r πref β x y = 0 := by
  refine ⟨((optimalPolicy_spec ρ r πref hβ).2.2.2.1 x _).2 ⟨y, hy, by simp⟩, ?_⟩
  have h := (optimalPolicy_spec ρ r πref hβ).2.2.2.2.2.2.2 x y
  rw [hy, lt_self_iff_false, iff_false, not_lt] at h
  exact nonpos_iff_eq_zero.1 h

end CSLibExtTest.MachineLearning.KLRegularizedOptimalPolicy
