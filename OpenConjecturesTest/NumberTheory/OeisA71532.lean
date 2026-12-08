/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA71532.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA71532

example : threeHalvesPowerParityBalance 0 = 0 := by decide
example : threeHalvesPowerParityBalance 1 = 1 := by decide
example : threeHalvesPowerParityBalance 2 = 0 := by decide
example : threeHalvesPowerParityBalance 4 = 2 := by decide
example : threeHalvesPowerParityBalance 9 = 5 := by decide
example (h : three_halves_parity_balance_log_square_order) :
    ∃ C : ℝ, 0 < C := by
  have order_claim : ∃ C : ℝ, 0 < C ∧ Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (threeHalvesPowerParityBalance n : ℝ))
      (fun n : ℕ => C * Real.log n ^ 2) := h
  rcases order_claim with ⟨C, hC, _⟩
  exact ⟨C, hC⟩

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : three_halves_parity_balance_exceeds_square_root) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (threeHalvesPowerParityBalance n : ℝ) > Real.sqrt n) := by
  exact h

example (h :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (threeHalvesPowerParityBalance n : ℝ) > Real.sqrt n)) :
      three_halves_parity_balance_exceeds_square_root := by
  exact h

example (h : three_halves_parity_balance_log_square_order) :
    (∃ C : ℝ, 0 < C ∧ Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (threeHalvesPowerParityBalance n : ℝ))
    (fun n : ℕ => C * Real.log n ^ 2)) := by
  exact h

example (h :
    (∃ C : ℝ, 0 < C ∧ Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (threeHalvesPowerParityBalance n : ℝ))
    (fun n : ℕ => C * Real.log n ^ 2))) : three_halves_parity_balance_log_square_order := by
  exact h
