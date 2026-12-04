/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleyRandomOrder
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
