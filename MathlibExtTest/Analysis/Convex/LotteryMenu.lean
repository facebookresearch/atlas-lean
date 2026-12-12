/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LotteryMenu
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Positive mixtures of nonconvex lottery menus -/

open Set
open MathlibExt.Economics.LotteryMenu MathlibExt.Economics.MenuSupportFunctionsWanted

private def left : Fin 2 → ℝ := ![1, 0]
private def right : Fin 2 → ℝ := ![0, 1]

private theorem left_mem : left ∈ lotterySimplex (Fin 2) := by
  refine ⟨fun i => ?_, by norm_num [left, Fin.sum_univ_two]⟩
  fin_cases i <;> norm_num [left]

private theorem right_mem : right ∈ lotterySimplex (Fin 2) := by
  refine ⟨fun i => ?_, by norm_num [right, Fin.sum_univ_two]⟩
  fin_cases i <;> norm_num [right]

private def menu : Menu (Fin 2) := by
  refine ⟨{left, right}, ⟨left, by simp⟩, ?_, ?_⟩
  · simpa only [Set.singleton_union] using
      (isClosed_singleton (x := left)).union (isClosed_singleton (x := right))
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · exact left_mem
    · rw [Set.mem_singleton_iff] at h
      exact h ▸ right_mem

-- The midpoint is attained in the self-mixture but not in the original nonconvex menu.
example : let midpoint : Fin 2 → ℝ := fun _ => 1 / 2
    midpoint ∈ (mix menu menu (1 / 2) (by norm_num) (by norm_num)).carrier ∧
      midpoint ∉ menu.carrier := by
  intro midpoint
  constructor
  · change midpoint ∈ menuMixture (Fin 2) menu.carrier menu.carrier (1 / 2)
    refine ⟨left, by simp [menu], right, by simp [menu], ?_⟩
    funext i
    fin_cases i <;> norm_num [midpoint, left, right]
  · change midpoint ∉ ({left, right} : Set (Fin 2 → ℝ))
    intro h
    rcases Set.mem_insert_iff.mp h with h | h
    · have he := congrFun h 0
      norm_num [midpoint, left] at he
    · rw [Set.mem_singleton_iff] at h
      have he := congrFun h 0
      norm_num [midpoint, right] at he

-- Distinct supports at an asymmetric weight distinguish the two mixture coefficients.
example : supportFunction (Fin 2)
    (mix menu (singleton right right_mem) (1 / 4) (by norm_num) (by norm_num)).carrier
      (![3, -2] : Fin 2 → ℝ) = -3 / 4 := by
  rw [support_mix]
  let u : Fin 2 → ℝ := ![3, -2]
  change (1 / 4 : ℝ) * sSup (payoff u '' {left, right}) +
    (1 - 1 / 4) * supportFunction (Fin 2) {right} u = _
  rw [Set.image_insert_eq, Set.image_singleton, csSup_pair, support_singleton]
  change (1 / 4 : ℝ) * max (payoff u left) (payoff u right) +
    (1 - 1 / 4) * payoff u right = _
  norm_num [payoff, u, left, right, Fin.sum_univ_two]
