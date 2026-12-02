/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MetricFacilityLocation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Real

namespace MathlibExtTest.GameTheory.MetricFacilityLocation

open MathlibExt.GameTheory.MetricFacilityLocation
open scoped ENNReal

private def profile (i : Fin 2) : ℝ := if i = 0 then 0 else 2

@[simp] private theorem expectENN_pointMass (x : ℝ) (c : ℝ → ℝ≥0∞) :
    (PMF.pure x).expectENN c = c x := by
  classical
  rw [PMF.expectENN_eq_sum_of_finite_support (s := {x})]
  · simp
  · intro y hy
    simpa [PMF.pure_apply] using hy

example : agentCost profile 1 (PMF.pure (0 : ℝ)) = 2 := by
  norm_num [agentCost, profile, edist_dist, Real.dist_eq]

example : (PMF.pure (1 : ℝ)).expectENN (socialCost profile) = 2 := by
  rw [expectENN_pointMass]
  norm_num [socialCost, Fin.sum_univ_two, profile, edist_dist, Real.dist_eq]

example : IsGroupStrategyproof (ι := Fin 2) (fun _ => PMF.pure (1 : ℝ)) :=
  isGroupStrategyproof_const _

example : IsStrategyproof (ι := Fin 2) (fun _ => PMF.pure (1 : ℝ)) :=
  isStrategyproof_of_isGroupStrategyproof (isGroupStrategyproof_const _)

example : ¬ IsApproximation (ι := Fin 2) (fun _ => PMF.pure (1 : ℝ)) socialCost 1 := by
  intro h
  let x : Fin 2 → ℝ := fun _ => 0
  have hbound := h x
  have hinf : (⨅ y : ℝ, socialCost x y) = 0 := by
    apply le_antisymm _ bot_le
    exact (iInf_le _ 0).trans (by simp [socialCost, x])
  have hcost : (PMF.pure (1 : ℝ)).expectENN (socialCost x) = 2 := by
    rw [expectENN_pointMass]
    norm_num [socialCost, Fin.sum_univ_two, x, edist_dist, Real.dist_eq]
  rw [hinf, hcost] at hbound
  simp at hbound

/-- A fair coin between the two agents' locations `0` and `2`. -/
private noncomputable def coin : PMF ℝ :=
  PMF.ofFinset (fun y => if y = 0 ∨ y = 2 then 2⁻¹ else 0) {0, 2}
    (by rw [Finset.sum_pair (by norm_num)]; simp [ENNReal.inv_two_add_inv_two])
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2])

private theorem expectENN_coin (c : ℝ → ℝ≥0∞) :
    coin.expectENN c = 2⁻¹ * c 0 + 2⁻¹ * c 2 := by
  have hs : ∀ y ∉ ({0, 2} : Finset ℝ), coin y = 0 := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [coin, PMF.ofFinset_apply, hy.1, hy.2]
  rw [PMF.expectENN_eq_sum_of_finite_support coin {0, 2} hs, Finset.sum_pair (by norm_num)]
  simp [coin, PMF.ofFinset_apply]

/-- With two possible locations, the expected distance is `1`, not the worst case `2`. -/
example : agentCost profile 0 coin = 1 := by
  rw [agentCost, expectENN_coin]
  simp [profile, edist_dist, Real.dist_eq, ENNReal.inv_mul_cancel]

example : agentCost profile 1 coin = 1 := by
  rw [agentCost, expectENN_coin]
  simp [profile, edist_dist, ENNReal.inv_mul_cancel]

/-- The expected maximum is `2` even though each agent's expected distance is only `1`. -/
example : coin.expectENN (maxCost profile) = 2 := by
  rw [expectENN_coin]
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp only [maxCost, hu, Finset.sup_insert, Finset.sup_singleton]
  simp [profile, edist_dist, Real.dist_eq]
  rw [← mul_add, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Moving one unit right of agent `0`'s report gives that agent a profitable misreport. -/
example : ¬ IsStrategyproof (ι := Fin 2) (fun x : Fin 2 → ℝ => PMF.pure (x 0 + 1)) := by
  intro h
  have h0 := h (fun _ => 0) 0 (-1)
  simp [agentCost, edist_dist, Real.dist_eq] at h0

example : IsStrategyproof (ι := Fin 2) (fun x : Fin 2 → ℝ => PMF.pure (x 0)) := by
  intro x i r
  by_cases hi : i = 0
  · subst hi
    simp [agentCost]
  · simp [agentCost, Function.update_of_ne (Ne.symm hi)]

/-- Agent `1` picks the side of `0` that their report lies on. -/
private noncomputable def side : Mechanism (Fin 2) ℝ :=
  fun x => PMF.pure (if 0 ≤ x 1 then 1 else -1)

/-- An indifferent agent can join a deviation that helps someone else. -/
example : ¬ IsGroupStrategyproof side := by
  intro h
  refine h ![-1, 0] ![-1, -1] Finset.univ (by simp) ⟨?_, 0, by simp, ?_⟩
  · intro i _
    fin_cases i <;> simp [side, agentCost, edist_dist, Real.dist_eq] <;> norm_num
  · simp [side, agentCost, edist_dist, Real.dist_eq]
    norm_num

/-- With one agent, reporting their location attains the deterministic infimum. -/
example : IsApproximation (ι := Fin 1) (fun x : Fin 1 → ℝ => PMF.pure (x 0)) socialCost 1 := by
  intro x
  simp [socialCost]

end MathlibExtTest.GameTheory.MetricFacilityLocation
