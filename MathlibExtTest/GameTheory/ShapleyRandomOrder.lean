/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleyRandomOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory.ShapleyValue

private def before {n : ℕ} (i : Fin n) (e : Fin (Fintype.card (Fin n)) ≃ Fin n) :
    Finset (Fin n) :=
  univ.filter fun j => e.symm j < e.symm i

private noncomputable def orderAverage {n : ℕ} (v : CoopGame (Fin n)) (i : Fin n) : ℝ :=
  (∑ e : Fin (Fintype.card (Fin n)) ≃ Fin n,
    (v.charFun ↑(insert i (before i e)) - v.charFun ↑(before i e))) / (Fintype.card (Fin n)).factorial

open Classical in
private noncomputable def grandCost (n : ℕ) [NeZero n] (cost : ℝ) : CoopGame (Fin n) where
  charFun S := if S = Set.univ then cost else 0
  empty := by simp [Set.empty_ne_univ]

-- Compute the marginal of each order from the game, then sum the nonzero marginals.
private theorem grandCost_orderAverage (n : ℕ) [NeZero n] (cost : ℝ) (i : Fin n) :
    orderAverage (grandCost n cost) i =
      ((univ.filter fun e => insert i (before i e) = univ).card : ℝ) * cost /
        (Fintype.card (Fin n)).factorial := by
  have hbefore (e : Fin (Fintype.card (Fin n)) ≃ Fin n) :
      (↑(before i e) : Set (Fin n)) ≠ Set.univ := by
    intro he
    have hi : i ∈ (↑(before i e) : Set (Fin n)) := he ▸ Set.mem_univ i
    simp [before] at hi
  unfold orderAverage
  simp only [grandCost, hbefore, ite_false, sub_zero]
  simp only [← coe_univ, coe_inj]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

-- The sole player's first and only marginal is its stand-alone cost.
example : orderAverage (grandCost 1 7) 0 = 7 ∧ shapleyFormula (grandCost 1 7) 0 = 7 := by
  constructor
  · rw [grandCost_orderAverage]
    have h : (univ.filter fun e => insert (0 : Fin 1) (before 0 e) = univ).card = 1 := by
      decide
    rw [h]
    norm_num [Fintype.card_fin]
  · rw [shapleyFormula_apply]
    have h : (univ.filter fun S : Finset (Fin 1) => 0 ∈ S) = {univ} := by decide
    rw [h, sum_singleton]
    have he : (univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    rw [he, coe_univ, coe_empty]
    norm_num [grandCost, shapleyWeight, Set.empty_ne_univ]

-- Enumerate all six orders without the theorem: exactly two end with each player.
example (i : Fin 3) : orderAverage (grandCost 3 1) i = 1 / 3 := by
  rw [grandCost_orderAverage]
  have h : ∀ j : Fin 3, (univ.filter fun e => insert j (before j e) = univ).card = 2 := by
    decide
  norm_num [h i, Fintype.card_fin, Nat.factorial]

-- Independently, only the grand coalition contributes to the subset sum, with weight `1/3`.
example (i : Fin 3) : shapleyFormula (grandCost 3 1) i = 1 / 3 := by
  rw [shapleyFormula_apply]
  have h : ∀ S : Finset (Fin 3), ∀ j : Fin 3, S.erase j ≠ univ := by decide
  simp only [grandCost, ← coe_univ, coe_inj, h, ite_false, sub_zero, mul_ite, mul_one, mul_zero]
  have hm : (univ : Finset (Fin 3)) ∈ univ.filter (fun S : Finset (Fin 3) => i ∈ S) := by simp
  rw [sum_ite_eq', ite_eq_left hm]
  norm_num [shapleyWeight, Fintype.card_fin, Nat.factorial]

-- The public theorem rewrites the subset formula into the random-order average.
example (v : CoopGame (Fin 3)) : shapleyFormula v 0 = orderAverage v 0 := by
  simpa only [orderAverage, before] using shapleyFormula_eq_average_marginal v 0

/-! ### The public order interface -/

-- The original random-order formula already gives the average in marginal-vector notation.
example {P : Type*} [DecidableEq P] [Fintype P] (v : CoopGame P) (i : P) :
    shapleyFormula v i = (∑ e : Fin (Fintype.card P) ≃ P, marginalVector v e i) /
      (Fintype.card P).factorial := shapleyFormula_eq_average_marginal v i

-- Two concrete orders of two players: `0` then `1`, and `1` then `0`.
private def ord01 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)

private def ord10 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := ord01.trans (Equiv.swap 0 1)

open Classical in
-- Two complements: only the pair is worth anything.
private noncomputable def pairGame : CoopGame (Fin 2) where
  charFun S := if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then 1 else 0
  empty := by simp

example : predecessors ord01 0 = ∅ ∧ predecessors ord01 1 = {0} := by decide

example : predecessors ord10 1 = ∅ ∧ predecessors ord10 0 = {1} := by decide

-- The later player earns the whole surplus, so reversing the order reverses the payoffs.
example : marginalVector pairGame ord01 0 = 0 ∧ marginalVector pairGame ord01 1 = 1 := by
  have h0 : predecessors ord01 0 = ∅ := by decide
  have h1 : predecessors ord01 1 = {0} := by decide
  simp [marginalVector, pairGame, h0, h1]

example : marginalVector pairGame ord10 0 = 1 ∧ marginalVector pairGame ord10 1 = 0 := by
  have h0 : predecessors ord10 0 = {1} := by decide
  have h1 : predecessors ord10 1 = ∅ := by decide
  simp [marginalVector, pairGame, h0, h1]

-- One fixed order treats the two interchangeable players differently.
example : marginalVector pairGame ord01 0 ≠ marginalVector pairGame ord01 1 := by
  have h0 : predecessors ord01 0 = ∅ := by decide
  have h1 : predecessors ord01 1 = {0} := by decide
  simp [marginalVector, pairGame, h0, h1]

-- The telescoping total, by the theorem and by direct computation.
example : ∑ i, marginalVector pairGame ord01 i = 1 := by
  rw [sum_marginalVector]
  simp [pairGame]

example : ∑ i, marginalVector pairGame ord01 i = 1 := by
  have h0 : predecessors ord01 0 = ∅ := by decide
  have h1 : predecessors ord01 1 = {0} := by decide
  rw [Fin.sum_univ_two]
  simp [marginalVector, pairGame, h0, h1]

-- A proper prefix telescopes to its own worth, for any game on three players.
example (v : CoopGame (Fin 3)) :
    ∑ i ∈ ({0, 1} : Finset (Fin 3)), marginalVector v (finCongr (Fintype.card_fin 3)) i =
      v.charFun ↑({0, 1} : Finset (Fin 3)) := by
  have h : orderPrefix (finCongr (Fintype.card_fin 3)) 2 = {0, 1} := by decide
  rw [← h]
  exact sum_marginalVector_orderPrefix v _ (by decide)

-- With no players, the marginal vector is empty and the grand coalition is worth nothing.
example (v : CoopGame (Fin 0)) (e : Fin (Fintype.card (Fin 0)) ≃ Fin 0) :
    ∑ i, marginalVector v e i = 0 ∧ v.charFun Set.univ = 0 := by
  refine ⟨by simp, ?_⟩
  rw [← sum_marginalVector v e]
  simp

/-! ### Counting the orders with given predecessors -/

-- Two predecessors out of four players: `2! * 1! = 2` orders, by the theorem.
example : Fintype.card {e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 // predecessors e 0 = {1, 2}} =
    2 := by
  rw [card_orders_predecessors_eq 0 {1, 2} (by decide)]
  decide

-- The same count by enumerating all 24 orders.
example : (univ.filter fun e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 =>
    predecessors e 0 = {1, 2}).card = 2 := by
  decide

-- A coalition containing the player is never its predecessor set, though the factorial
-- expression for its size is positive.
example : Fintype.card {e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 // predecessors e 0 = {0, 1}} =
      0 ∧
    ({0, 1} : Finset (Fin 4)).card.factorial *
      (Fintype.card (Fin 4) - 1 - ({0, 1} : Finset (Fin 4)).card).factorial = 2 := by
  refine ⟨card_orders_predecessors_eq_of_mem 0 {0, 1} (by decide), by decide⟩
