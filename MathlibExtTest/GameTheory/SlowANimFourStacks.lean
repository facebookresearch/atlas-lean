/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SlowANimFourStacks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for four-stack Slow {1, 2}-Nim -/

open MetaMathlibExt

-- With three single-token stacks, any legal move leaves one or two such stacks.
-- The next player can always clear them in one move.
private theorem zero_one_one_one_isP :
    SpragueGrundy.IsP (slowANimGame 4 {1, 2}) (![0, 1, 1, 1] : Fin 4 → ℕ) := by
  apply (SpragueGrundy.isP_iff _ _).mpr
  intro q hq hP
  have hm := mem_slowANimGame_moves_one_two_iff.mp hq
  apply (SpragueGrundy.isP_iff _ _).mp hP (fun _ => 0) _ (slowANim_isP_zero _ _)
  apply mem_slowANimGame_moves_one_two_iff.mpr
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ] at hm ⊢
  omega

example : SpragueGrundy.IsP (slowANimGame 4 {1, 2}) (![0, 1, 1, 1] : Fin 4 → ℕ) ∧
    (Even (0 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ)) := by
  exact ⟨zero_one_one_one_isP, by decide⟩

-- With the same count of odd stacks but a taller even stack, playing on stacks 0 and 3 wins.
example : ¬ SpragueGrundy.IsP (slowANimGame 4 {1, 2}) (![1, 1, 1, 2] : Fin 4 → ℕ) ∧
    ¬ ((∀ i : Fin 4, Even ((![1, 1, 1, 2] : Fin 4 → ℕ) i)) ∨
      (Even (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (2 : ℕ))) := by
  refine ⟨?_, by decide⟩
  intro hP
  apply (SpragueGrundy.isP_iff _ _).mp hP _ _ zero_one_one_one_isP
  apply mem_slowANimGame_moves_one_two_iff.mpr
  decide

-- A nonzero all-even position: the only move leaves one token, which can be cleared.
example : SpragueGrundy.IsP (slowANimGame 4 {1, 2}) (![0, 0, 0, 2] : Fin 4 → ℕ) ∧
    (∀ i : Fin 4, Even ((![0, 0, 0, 2] : Fin 4 → ℕ) i)) := by
  refine ⟨(SpragueGrundy.isP_iff _ _).mpr ?_, by decide⟩
  refine fun (q : Fin 4 → ℕ) hq hP => ?_
  obtain ⟨hcoord, hsumLt, _⟩ := mem_slowANimGame_moves_one_two_iff.mp hq
  apply (SpragueGrundy.isP_iff _ _).mp hP (fun _ => 0) _ (slowANim_isP_zero _ _)
  apply mem_slowANimGame_moves_one_two_iff.mpr
  have hsum : ∑ i, q i = 1 := by
    have h₃ := (hcoord 3).2
    simp only [Fin.sum_univ_four] at hsumLt ⊢
    simp at h₃ hsumLt
    omega
  refine ⟨fun i => ⟨Nat.zero_le _, ?_⟩, by simp [hsum]⟩
  have hi := Finset.single_le_sum (f := q) (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)
  omega

-- The public classification, used at a sorted concrete position.
example : SpragueGrundy.IsP (slowANimGame 4 {1, 2}) (![2, 3, 3, 5] : Fin 4 → ℕ) := by
  have hsorted : Monotone (![2, 3, 3, 5] : Fin 4 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | decide | (simp at hij)
  exact (slowANim_one_two_four_isP_iff _ hsorted).mpr (Or.inr (by decide))
