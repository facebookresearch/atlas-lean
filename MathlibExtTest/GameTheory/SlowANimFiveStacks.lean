/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SlowANimFiveStacks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for five-stack Slow {1, 2}-Nim -/

open MetaMathlibExt

private theorem zero_isP : SlowANimIsP {1, 2} (fun _ : Fin 5 => 0) :=
  slowANimIsP_iff.mpr (slowANim_isP_zero 5 {1, 2})

private theorem three_ones_isP {p : Fin 5 → ℕ} (hle : ∀ i, p i ≤ 1) (hsum : ∑ i, p i = 3) :
    SlowANimIsP {1, 2} p := by
  apply (slowANimIsP_one_two_iff p).mpr
  rintro q ⟨hq, hlow, hhigh⟩ hP
  have hqle (i : Fin 5) := (hq i).1.trans (hle i)
  apply (slowANimIsP_one_two_iff q).mp hP (fun _ => 0) _ zero_isP
  simp only [Finset.sum_const_zero, Nat.zero_le, true_and, zero_add]
  exact ⟨hqle, by omega, by omega⟩

-- No legal move from the empty vector, whose parity pattern is EEEEE.
example : SlowANimIsP {1, 2} (fun _ : Fin 5 => 0) ∧ ∀ _ : Fin 5, Even (0 : ℕ) :=
  ⟨zero_isP, by decide⟩

-- For EEOOO with three tokens, any follower has one or two tokens and can be cleared.
example : SlowANimIsP {1, 2} (![0, 0, 1, 1, 1] : Fin 5 → ℕ) ∧
    Even (0 : ℕ) ∧ Even (0 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) := by
  exact ⟨three_ones_isP (by decide) (by decide), by decide⟩

-- The same number of odd stacks need not give a P-position. Playing on the last two
-- stacks of EOOOE produces three single-token stacks, so this input is winning.
example : ¬ SlowANimIsP {1, 2} (![0, 1, 1, 1, 2] : Fin 5 → ℕ) ∧
    ¬ ((∀ i, Even ((![0, 1, 1, 1, 2] : Fin 5 → ℕ) i)) ∨
      (Even (0 : ℕ) ∧ Even (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (2 : ℕ)) ∨
      (Odd (0 : ℕ) ∧ Odd (1 : ℕ) ∧ Even (1 : ℕ) ∧ Even (1 : ℕ) ∧ Odd (2 : ℕ)) ∨
      (Odd (0 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Even (2 : ℕ))) := by
  refine ⟨fun h => ?_, by decide⟩
  exact (slowANimIsP_one_two_iff _).mp h (![0, 1, 1, 0, 1] : Fin 5 → ℕ) (by decide)
    (three_ones_isP (by decide) (by decide))

-- The theorem's public API at the two patterns with a positive even stack above an odd stack.
example : SlowANimIsP {1, 2} (![1, 1, 2, 2, 3] : Fin 5 → ℕ) := by
  have hs : Monotone (![1, 1, 2, 2, 3] : Fin 5 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | decide | (simp at hij)
  exact slowANimIsP_iff.mpr ((slowANim_one_two_five_isP_iff _ hs).mpr (Or.inr (Or.inr (Or.inl
    (by decide)))))

example : SlowANimIsP {1, 2} (![1, 1, 1, 1, 2] : Fin 5 → ℕ) := by
  have hs : Monotone (![1, 1, 1, 1, 2] : Fin 5 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | decide | (simp at hij)
  exact slowANimIsP_iff.mpr ((slowANim_one_two_five_isP_iff _ hs).mpr (Or.inr (Or.inr (Or.inr
    (by decide)))))
