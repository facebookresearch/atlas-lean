/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OffPolicyDensityRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Off-policy density ratio tests

A one-state MDP with three actions, discount `1/2`, and rewards `(2, 6, 9)`.
The target occupancy is `(1/4, 3/4, 0)`. The data mass `(1/2, 1/2, 0)` gives
ratios `(1/2, 3/2, 0)`, including a covered `0/0` pair; reweighting recovers
`5`, versus the raw data mean `4`. With data mass `(1, 0, 0)`, reweighting
instead gives `1/2`.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision

private noncomputable def toy : MDP Unit (Fin 3) ℝ where
  reward _ := ![2, 6, 9]
  prob _ _ _ := 1

private theorem toy_stochastic : toy.Stochastic := by
  constructor
  · intro s a t
    norm_num [toy]
  · intro s a
    simp [toy]

private noncomputable def target : Unit → Fin 3 → ℝ := fun _ => ![1 / 4, 3 / 4, 0]

private theorem target_stochastic : IsRowStochastic target := by
  refine ⟨fun s a => ?_, fun s => ?_⟩
  · fin_cases a <;> norm_num [target]
  · norm_num [target, Fin.sum_univ_three]

private noncomputable def start : Unit → ℝ := fun _ => 1

private theorem start_sum : ∑ s, start s = 1 := by simp [start]

private theorem hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem hγ1 : (1 / 2 : ℝ) < 1 := by norm_num

private theorem toy_occupancy (p : Unit × Fin 3) :
    occupancy toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic start p =
      target p.1 p.2 := by
  rcases p with ⟨⟨⟩, a⟩
  have hMass : chainOccupancy (stateKernel toy target)
      (isRowStochastic_stateKernel toy_stochastic target_stochastic) (1 / 2) hγ0 hγ1 start () = 1 := by
    simpa using sum_chainOccupancy
      (isRowStochastic_stateKernel toy_stochastic target_stochastic) hγ0 hγ1 start_sum
  rw [occupancy]
  change chainOccupancy (stateKernel toy target)
    (isRowStochastic_stateKernel toy_stochastic target_stochastic) (1 / 2) hγ0 hγ1 start () *
      target () a = target () a
  rw [hMass, one_mul]

private theorem toy_reward (s : Unit) (a : Fin 3) : toy.reward s a = ![2, 6, 9] a := rfl

private noncomputable def dataMass (p : Unit × Fin 3) : ℝ := ![1 / 2, 1 / 2, 0] p.2

private theorem covered (p : Unit × Fin 3) (h : dataMass p = 0) :
    occupancy toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic start p = 0 := by
  obtain ⟨s, a⟩ := p
  rw [toy_occupancy]
  fin_cases a <;> norm_num [dataMass] at h
  norm_num [target]

example :
    (fun a : Fin 3 =>
      offPolicyDensityRatio toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic start
        dataMass ((), a)) = ![(1 / 2 : ℝ), 3 / 2, 0] := by
  funext a
  fin_cases a <;> norm_num [offPolicyDensityRatio, toy_occupancy, target, dataMass]

private theorem weighted_return :
    (∑ p : Unit × Fin 3, dataMass p *
      offPolicyDensityRatio toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic start
        dataMass p * toy.reward p.1 p.2) = 5 := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, offPolicyDensityRatio, toy_occupancy, toy_reward, target, dataMass]

private theorem target_return :
    (1 - (1 / 2 : ℝ)) * (∑ s, start s *
      stochPolicyValue toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic s) = 5 :=
  (normalizedReturn_eq_sum_offPolicyDensityRatio toy_stochastic hγ0 hγ1 target_stochastic
    start dataMass covered).trans weighted_return

example : (∑ p : Unit × Fin 3, dataMass p * toy.reward p.1 p.2) = 4 := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, dataMass, toy]

private noncomputable def uncoveredMass (p : Unit × Fin 3) : ℝ := ![1, 0, 0] p.2

example : uncoveredMass ((), 1) = 0 ∧
    0 < occupancy toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic start ((), 1) := by
  norm_num [uncoveredMass, toy_occupancy, target]

private theorem uncovered_weighted_return :
    (∑ p : Unit × Fin 3, uncoveredMass p *
      offPolicyDensityRatio toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic start
        uncoveredMass p * toy.reward p.1 p.2) = 1 / 2 := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, offPolicyDensityRatio, toy_occupancy, toy_reward, target,
    uncoveredMass]

example :
    (∑ p : Unit × Fin 3, uncoveredMass p *
      offPolicyDensityRatio toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic start
        uncoveredMass p * toy.reward p.1 p.2) ≠
      (1 - (1 / 2 : ℝ)) * (∑ s, start s *
        stochPolicyValue toy (1 / 2) toy_stochastic hγ0 hγ1 target target_stochastic s) := by
  rw [uncovered_weighted_return, target_return]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision
