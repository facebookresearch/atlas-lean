/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.ReadOnceBranchingProgram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for read-once branching programs and space-bounded pseudorandomness -/

namespace Cslib.Complexity.Classes

private def emptyProgram : ReadOnceBranchingProgram 2 0 where
  layerSize := fun _ => 2
  width_le := fun _ => le_rfl
  start := 1
  next := Fin.elim0
  accepts := fun state => state == 1

example : emptyProgram.eval Fin.elim0 = true := by
  exact emptyProgram.eval_eq_accepts_of_trace _ (fun _ => (1 : Fin 2)) rfl (fun i => Fin.elim0 i)

private def bitState (b : Bool) : Fin 2 := if b then 1 else 0

private def parity : ReadOnceBranchingProgram 2 2 where
  layerSize := fun _ => 2
  width_le := fun _ => le_rfl
  start := 0
  next := fun _ state b => bitState (xor (state == 1) b)
  accepts := fun state => state == 1

-- The explicit prefix trace checks the two transitions independently of the evaluator.
example (y : Fin 2 → Bool) : parity.eval y = xor (y 0) (y 1) := by
  let trace : Fin 3 → Fin 2 := Fin.cases 0 (Fin.cases (bitState (y 0))
    (fun _ => bitState (xor (y 0) (y 1))))
  rw [parity.eval_eq_accepts_of_trace y trace rfl]
  · cases h₀ : y 0 <;> cases h₁ : y 1 <;> simp [trace, parity, bitState, h₀, h₁] <;> decide
  · intro i
    fin_cases i <;> cases h₀ : y 0 <;> cases h₁ : y 1 <;>
      simp [trace, parity, bitState, h₀, h₁] <;> decide

private def accepts01 : ReadOnceBranchingProgram 2 2 where
  layerSize := fun _ => 2
  width_le := fun _ => le_rfl
  start := 1
  next := fun i state b => bitState ((state == 1) && (b == (i == 1)))
  accepts := fun state => state == 1

-- Reading 01 preserves the matching-prefix state through both transitions.
example : accepts01.eval (fun i => i == 1) = true := by
  refine (accepts01.eval_eq_accepts_of_trace _ (fun _ => (1 : Fin 2)) rfl ?_).trans ?_
  · intro i
    fin_cases i <;> rfl
  · rfl

-- Reading 10 loses the match at the first transition and cannot recover it.
example : accepts01.eval (fun i => i == 0) = false := by
  refine (accepts01.eval_eq_accepts_of_trace _
    (fun i : Fin 3 => (if i = 0 then 1 else 0 : Fin 2)) rfl ?_).trans ?_
  · intro i
    fin_cases i <;> rfl
  · rfl

private def firstBit : ReadOnceBranchingProgram (2 ^ 1) 1 where
  layerSize := fun _ => 2
  width_le := fun _ => le_rfl
  start := 0
  next := fun _ _ b => bitState b
  accepts := fun state => state == 1

private theorem firstBit_eval (y : Fin 1 → Bool) : firstBit.eval y = y 0 := by
  let trace : Fin 2 → Fin 2 := Fin.cases 0 (fun _ => bitState (y 0))
  rw [firstBit.eval_eq_accepts_of_trace y trace rfl]
  · cases h : y 0 <;> simp [trace, firstBit, bitState, h] <;> decide
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

-- Identity leaves both sampling experiments unchanged, including at length zero.
example (d s : ℕ) : IsSpaceBoundedPRG (id : (Fin d → Bool) → _) s 0 := by
  apply (isSpaceBoundedPRG_iff_counts _ _ _).mpr
  intro P
  simp

-- A uniform one-bit word passes the first-bit test once out of two outcomes;
-- the constant-zero generator (with the unique empty seed) never passes.
example : ¬ IsSpaceBoundedPRG (fun (_ : Fin 0 → Bool) (_ : Fin 1) => false) 1 (1 / 4) := by
  intro h
  have htest := (isSpaceBoundedPRG_iff_counts _ _ _).mp h firstBit
  simp only [firstBit_eval, Bool.false_eq_true, Finset.filter_false, Finset.card_empty,
    Nat.cast_zero, zero_div, zero_sub, abs_neg] at htest
  have hcount : (Finset.univ.filter fun y : Fin 1 → Bool => y 0 = true).card = 1 := by
    decide +kernel
  have htotal : Fintype.card (Fin 1 → Bool) = 2 := by decide +kernel
  rw [hcount, htotal] at htest
  norm_num at htest

end Cslib.Complexity.Classes
