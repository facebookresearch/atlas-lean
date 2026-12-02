/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA100800.Statement

open OpenConjectures.NumberTheory.OeisA100800



example : f 10 = 11 := by decide
example : f 99 = 117 := by decide
example : f 0 = 0 := by decide

example (h : digitSumMultipleExists) : firstDigitSumMultiple 10 ≠ 0 := h 10 (by decide)


example : firstDigitSumMultiple 1 = 2 := by
  classical
  have hx : ∃ k : ℕ, 1 ∣ Nat.iterate f (k+1) 1 := ⟨0, by simp⟩
  have hk : Nat.find hx = 0 := (Nat.find_eq_zero hx).mpr (by simp)
  simp only [firstDigitSumMultiple]
  rw [dite_eq_left hx, hk]
  decide


private theorem zeroIterate (k : ℕ) : Nat.iterate f k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, show f 0 = 0 by decide, ih]
example : firstDigitSumMultiple 0 = 0 := by
  classical
  unfold firstDigitSumMultiple
  dsimp only
  split
  · exact zeroIterate _
  · rfl
example : digitSumMultipleExists ↔
    ∀ n : ℕ, n ≠ 0 → firstDigitSumMultiple n ≠ 0 := Iff.rfl
