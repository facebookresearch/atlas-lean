/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.RentDivision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for rent division, envy-free solutions and maximin solutions

The three-room example of Gal, Mash, Procaccia and Zick: the total rent is `3`, and player `i`
values room `i` at `3` and the two other rooms at `0`. Giving every player their own room, the
prices `(3, 0, 0)` make an envy-free solution whose smallest utility is `0`, which is not a
maximin solution; the prices `(1, 1, 1)` make a maximin solution, with every utility `2`. Under any
solution the utilities sum to at most `3 · 3 - 3 = 6`, so their minimum is at most `2`.
-/

namespace MathlibExt.GameTheory.FairDivision.RentDivision

open Finset

/-- The three-room instance: rent `3`, player `i` values room `i` at `3` and the others at `0`. -/
private noncomputable def threeRooms : Instance 3 where
  rent := 3
  value i j := if i = j then 3 else 0
  rent_nonneg := by norm_num
  value_nonneg i j := by split_ifs <;> norm_num
  sum_value i := by simp

/-- Everyone gets their own room; player `0` pays the whole rent. -/
private noncomputable def unequal : threeRooms.Solution where
  assign := Equiv.refl _
  price := ![3, 0, 0]
  sum_price := by simp [Fin.sum_univ_three, threeRooms]

/-- Everyone gets their own room at the price `1`. -/
private noncomputable def equal : threeRooms.Solution where
  assign := Equiv.refl _
  price := fun _ => 1
  sum_price := by simp [threeRooms]

private theorem unequal_isEnvyFree : unequal.IsEnvyFree := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Instance.utility, threeRooms, unequal]

private theorem equal_isEnvyFree : equal.IsEnvyFree := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Instance.utility, threeRooms, equal]

private theorem iInf_equal : ⨅ i, threeRooms.utility equal.price i (equal.assign i) = 2 := by
  have : ∀ i, threeRooms.utility equal.price i (equal.assign i) = 2 := fun i => by
    simp [Instance.utility, threeRooms, equal]; norm_num
  simp only [this, ciInf_const]

/-- Under any solution of the three-room instance, the smallest utility is at most `2`. -/
private theorem iInf_le_two (t : threeRooms.Solution) :
    ⨅ i, threeRooms.utility t.price i (t.assign i) ≤ 2 := by
  by_contra h
  push Not at h
  have hlt : ∀ i, 2 < threeRooms.utility t.price i (t.assign i) := fun i =>
    lt_of_lt_of_le h (ciInf_le (Finite.bddBelow_range _) i)
  have hv : ∀ i, threeRooms.value i (t.assign i) ≤ 3 := fun i => by
    simp only [threeRooms]
    split_ifs <;> norm_num
  have hp : ∑ i, t.price (t.assign i) = 3 := by
    rw [Equiv.sum_comp t.assign t.price, t.sum_price]
    rfl
  have hsum : ∑ i, threeRooms.utility t.price i (t.assign i) ≤ 6 := by
    simp only [Instance.utility, sum_sub_distrib, hp]
    have : ∑ i, threeRooms.value i (t.assign i) ≤ ∑ _i : Fin 3, (3 : ℝ) :=
      sum_le_sum fun i _ => hv i
    simp at this
    linarith
  have hgt : ∑ _i : Fin 3, (2 : ℝ) < ∑ i, threeRooms.utility t.price i (t.assign i) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => hlt i
  simp at hgt
  linarith

/-- With equal prices, the solution is a maximin solution. -/
example : equal.IsMaximin :=
  ⟨equal_isEnvyFree, fun t _ => iInf_equal ▸ iInf_le_two t⟩

/-- Charging one player the whole rent is envy-free but not a maximin solution. -/
example : unequal.IsEnvyFree ∧ ¬ unequal.IsMaximin := by
  refine ⟨unequal_isEnvyFree, fun h => ?_⟩
  have h1 := h.2 equal equal_isEnvyFree
  rw [iInf_equal] at h1
  have h2 : ⨅ i, threeRooms.utility unequal.price i (unequal.assign i) ≤ 0 := by
    refine (ciInf_le (Finite.bddBelow_range _) 0).trans ?_
    simp [Instance.utility, threeRooms, unequal]
  linarith

end MathlibExt.GameTheory.FairDivision.RentDivision
