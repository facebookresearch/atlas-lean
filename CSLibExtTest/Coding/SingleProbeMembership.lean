/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.SingleProbeMembership
import Mathlib.Tactic

/-! # The naive one-probe table can fail at an outsider even under lossless expansion -/

namespace CSLibExtTest.Coding.SingleProbeMembershipTest
open CSLibExt.Coding.SingleProbeMembership Finset

-- Eight disjoint rows of eight cells and one extra query across the first column.
private abbrev X := Option (Fin 8)
private abbrev Y := Fin 8 × Fin 8
private def f : X → Fin 8 → Y
  | some x, j => (x,j)
  | none, j => (j,0)
private def stored : Finset X := univ.erase none

-- Choose seven injectively assigned slots per vertex, all incident to that vertex.
-- This proves the expansion hypothesis for all sets, not just for the tested stored set.
private def priv : X × Fin 7 → Y
  | (some x,j) => (x,j.succ)
  | (none,j) => (j.castSucc,0)
private theorem expand (U : Finset X) : 7 * U.card ≤ (nbr f U).card := by
  have inj : Function.Injective priv := by decide
  have ht : ∀ x j, priv (x,j) ∈ nbr f U ∨ x ∉ U := by
    intro x j; by_cases hx : x ∈ U
    · left; cases x with
      | none => exact edge f hx j.castSucc
      | some a => exact edge f hx j.succ
    · exact Or.inr hx
  have hc := card_le_card_of_injOn (s := U ×ˢ (univ : Finset (Fin 7))) (t := nbr f U) priv
    (fun p hp ↦ (ht p.1 p.2).resolve_right (not_not.mpr (mem_product.mp hp).1)) inj.injOn
  simpa [Nat.mul_comm] using hc

-- Marking the whole neighbourhood of the eight stored rows makes every probe at none wrong.
example : (univ.filter fun j ↦ probe f (fun y ↦ decide (y ∈ nbr f stored)) none j = true).card =
    8 := by
  have h (j : Fin 8) : f none j ∈ nbr f stored :=
    edge f (show some j ∈ stored by simp [stored]) (0 : Fin 8)
  simp [probe, h]

-- Clearing the first column leaves exactly one wrong label per stored query and none for
-- the outside query. In particular, the resulting table is not just the neighbourhood bitmap.
example : ∀ x : X, (univ.filter fun j ↦ probe f (fun y ↦ decide (y.2 ≠ 0)) x j ≠
    decide (x ∈ stored)).card = if x.isSome then 1 else 0 := by decide

-- The general theorem guarantees ≤3/8 at ε=1/8 for every query, without assuming this table.
example : ∃ table : Y → Bool, ∀ x, ((univ.filter fun j ↦ probe f table x j ≠
    decide (x ∈ stored)).card : ℝ) / 8 ≤ 3/8 := by
  have ex (U : Finset X) (_ : U.card ≤ 16) :
      (1 - (1/8 : ℝ)) * 8 * U.card ≤ (nbr f U).card := by
    have h : (7 : ℝ) * U.card ≤ (nbr f U).card := by exact_mod_cast expand U
    linarith
  have h := exists_table f (K := 16) (by decide) (by norm_num) ex stored (by decide)
  norm_num at h ⊢; exact h

-- At ε = 1/8 < 1/6 the corollary gives error strictly below one half for every query.
example : ∃ table : Y → Bool, ∀ x, ((univ.filter fun j ↦ probe f table x j ≠
    decide (x ∈ stored)).card : ℝ) / 8 < 1/2 := by
  have ex (U : Finset X) (_ : U.card ≤ 16) :
      (1 - (1/8 : ℝ)) * 8 * U.card ≤ (nbr f U).card := by
    have h : (7 : ℝ) * U.card ≤ (nbr f U).card := by exact_mod_cast expand U
    linarith
  have h := exists_table_lt_half f (K := 16) (by decide) (by norm_num) (by norm_num) ex stored
    (by decide)
  norm_num at h ⊢; exact h

-- Overlap counts labels with multiplicity. Here a query with three labels has three hits on
-- `B = {0, 1}`, reaching the heavy threshold `3 * ε * d = 3` at `ε = 1/3`, `d = 3`, while its
-- labels reach only two distinct endpoints; a count of distinct endpoints would miss it.
private def g : Unit → Fin 3 → Fin 2
  | (), j => if j = 2 then 1 else 0

example : overlap g () univ = 3 ∧ 3 * (1 / 3 : ℝ) * 3 ≤ overlap g () univ ∧
    ((univ.image (g ())).filter (· ∈ (univ : Finset (Fin 2)))).card = 2 := by
  have h3 : overlap g () univ = 3 := by decide
  have h2 : ((univ.image (g ())).filter (· ∈ (univ : Finset (Fin 2)))).card = 2 := by decide
  refine ⟨h3, ?_, h2⟩
  rw [h3]; norm_num

end CSLibExtTest.Coding.SingleProbeMembershipTest
