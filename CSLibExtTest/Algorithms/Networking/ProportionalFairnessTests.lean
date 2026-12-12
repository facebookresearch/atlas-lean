/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.ProportionalFairness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Worked examples for proportional fairness of rate allocations -/

open Matrix

namespace Cslib.Algorithms.Networking

private def shared : RateNetwork 1 2 where
  capacity := fun _ => 2
  routing := fun _ _ => 1
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ _ => by norm_num

private theorem mem_shared (x : Fin 2 → ℝ) :
    x ∈ shared.feasible ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := by
  simp [RateNetwork.mem_feasible_iff, shared, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

-- The theorem applies to a feasible positive allocation, including competitors with zero rates.
example : shared.IsParetoEfficient ![1, 1] := by
  apply shared.isParetoEfficient_of_isProportionallyFair
  refine ⟨by norm_num [mem_shared], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro y hy
    have h := (mem_shared y).mp hy |>.2.2
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
    linarith

-- The boundary point is Pareto-efficient even though proportional fairness requires positive rates.
example : shared.IsParetoEfficient ![0, 2] ∧ ¬ shared.IsProportionallyFair ![0, 2] := by
  constructor
  · apply shared.isParetoEfficient_of_saturated_routes (by norm_num [mem_shared])
    intro i
    exact ⟨0, by norm_num [RateNetwork.mem_route_iff, shared],
      by norm_num [RateNetwork.saturated_iff, shared, Fin.sum_univ_two]⟩
  · intro hp
    have h := hp.2.1 (0 : Fin 2)
    norm_num at h

private noncomputable def uneven : Fin 2 → ℝ := ![1 / 2, 3 / 2]

-- A feasible reallocation gives a positive sum of relative gains despite no gain in total rate.
example : shared.IsParetoEfficient uneven ∧ ¬ shared.IsProportionallyFair uneven := by
  constructor
  · apply shared.isParetoEfficient_of_saturated_routes (by norm_num [mem_shared, uneven])
    intro i
    exact ⟨0, by norm_num [RateNetwork.mem_route_iff, shared],
      by norm_num [RateNetwork.saturated_iff, shared, uneven, Fin.sum_univ_two]⟩
  · intro hp
    have hh := hp.2.2 ![2, 0] (by norm_num [mem_shared])
    norm_num [Fin.sum_univ_two, uneven] at hh

-- Feasibility is part of the definitions: an allocation outside the constraint is neither.
example : ¬ shared.IsParetoEfficient ![2, 2] ∧ ¬ shared.IsProportionallyFair ![2, 2] := by
  have h : ![2, 2] ∉ shared.feasible := by norm_num [mem_shared]
  exact ⟨fun hn => h hn.1, fun hn => h hn.1⟩

private noncomputable def parkingLot (c : ℝ) (hc : 0 < c) : RateNetwork 4 5 where
  capacity := fun _ => c
  routing := Matrix.of fun l s => if s = 0 ∨ s = l.succ then 1 else 0
  capacity_pos := fun _ => hc
  routing_nonneg := by
    intro l s
    change 0 ≤ (if s = 0 ∨ s = l.succ then (1 : ℝ) else 0)
    split <;> norm_num

private theorem parking_load (c : ℝ) (hc : 0 < c) (y : Fin 5 → ℝ) (l : Fin 4) :
    (∑ s, (parkingLot c hc).routing l s * y s) = y 0 + y l.succ := by
  rw [Fin.sum_univ_succ]
  simp only [parkingLot, Matrix.of_apply, true_or, ite_true, one_mul]
  congr 1
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    have he : j.succ ≠ l.succ := fun h => hj (Fin.succ_injective _ h)
    simp [he]
  · simp

private noncomputable def parkingShares (c : ℝ) : Fin 5 → ℝ := Fin.cons (c / 5) (fun _ => 4*c/5)

private theorem parking_is_proportionally_fair (c : ℝ) (hc : 0 < c) :
    (parkingLot c hc).IsProportionallyFair (parkingShares c) := by
  have hpos (s : Fin 5) : 0 < parkingShares c s := by
    refine Fin.cases ?_ (fun _ => ?_) s <;>
      simp only [parkingShares, Fin.cons_zero, Fin.cons_succ] <;> positivity
  refine ⟨(parkingLot c hc).mem_feasible_iff.mpr ⟨fun s => (hpos s).le, fun l => ?_⟩,
    hpos, ?_⟩
  · rw [parking_load]
    simp only [parkingShares, Fin.cons_zero, Fin.cons_succ, parkingLot]
    linarith
  · intro y hy
    have hcap (l : Fin 4) : y 0 + y l.succ ≤ c := by
      have hh := ((parkingLot c hc).mem_feasible_iff.mp hy).2 l
      rwa [parking_load] at hh
    rw [Fin.sum_univ_succ]
    simp only [parkingShares, Fin.cons_zero, Fin.cons_succ]
    apply (mul_le_mul_iff_of_pos_left (show 0 < 4 * c by positivity)).mp
    rw [mul_zero, mul_add, Finset.mul_sum]
    have hlong : 4*c * ((y 0 - c/5) / (c/5)) = ∑ _ : Fin 4, 5 * (y 0 - c/5) := by
      simp
      field_simp [hc.ne']
    have hshort (l : Fin 4) : 4*c * ((y l.succ - 4*c/5) / (4*c/5)) =
        5 * (y l.succ - 4*c/5) := by
      field_simp [hc.ne']
    simp_rw [hlong, hshort]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun l _ => by linarith only [hcap l]

-- The long flow uses four links, so its proportional share is a quarter of a short flow's.
example (c : ℝ) (hc : 0 < c) :
    (parkingLot c hc).IsProportionallyFair (parkingShares c) ∧
    parkingShares c 0 = c / 5 ∧ ∀ l : Fin 4, parkingShares c l.succ = 4*c/5 :=
  ⟨parking_is_proportionally_fair c hc, rfl, fun _ => rfl⟩

-- The half-capacity allocation is max-min fair: any rate increase forces a decrease of an
-- equally large rate. The long flow and the four short flows thus have the textbook comparison.
example (c : ℝ) (hc : 0 < c) :
    let x : Fin 5 → ℝ := fun _ => c/2
    x ∈ (parkingLot c hc).feasible ∧ ∀ y ∈ (parkingLot c hc).feasible, ∀ i,
      x i < y i → ∃ j, x j ≤ x i ∧ y j < x j := by
  intro x
  have hx : x ∈ (parkingLot c hc).feasible := by
    apply (parkingLot c hc).mem_feasible_iff.mpr
    refine ⟨fun _ => by dsimp [x]; positivity, fun l => ?_⟩
    rw [parking_load]
    dsimp [x, parkingLot]
    linarith
  have hs (l : Fin 4) : (parkingLot c hc).Saturated x l := by
    rw [(parkingLot c hc).saturated_iff, parking_load]
    dsimp [x, parkingLot]
    ring
  have he := (parkingLot c hc).isParetoEfficient_of_saturated_routes hx (fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · exact ⟨0, by simp [RateNetwork.mem_route_iff, parkingLot], hs 0⟩
    · exact ⟨l, by simp [RateNetwork.mem_route_iff, parkingLot], hs l⟩)
  refine ⟨hx, fun y hy i hi => ?_⟩
  obtain ⟨j, hj⟩ := he.2 y hy i hi
  exact ⟨j, le_rfl, hj⟩

end Cslib.Algorithms.Networking
