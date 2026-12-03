/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation

/-! # Regression tests for Lucas sequence signs and growth -/

open MetaMathlibExt

private def params : LucasSequenceParams := ⟨3, 2, by decide⟩
private def negParams : LucasSequenceParams := ⟨-3, 2, by decide⟩
private def zeroPParams : LucasSequenceParams := ⟨0, -2, by decide⟩
private def negativeQ : LucasSequenceParams := ⟨1, -2, by decide⟩
private def negativePQ : LucasSequenceParams := ⟨-1, -2, by decide⟩
private def fibonacciPair : LucasSequenceParams := ⟨1, -1, by decide⟩

-- Use the public seeds and recurrence equations, without reducing either Lucas definition.
local macro "compute_lucas_terms " L:term : tactic =>
  `(tactic| (
    have u₂ : lucasU $L 2 = _ := lucasU_add_two $L 0
    have u₃ : lucasU $L 3 = _ := lucasU_add_two $L 1
    have v₂ : lucasV $L 2 = _ := lucasV_add_two $L 0
    have v₃ : lucasV $L 3 = _ := lucasV_add_two $L 1
    simp only [u₃, u₂, v₃, v₂, Nat.reduceAdd, lucasU_zero, lucasU_one, lucasV_zero, lucasV_one] <;>
      decide))

example : lucasU negParams 0 = 0 ∧ lucasV negParams 0 = 2 := by
  simpa only [lucasU_zero, lucasV_zero, mul_zero, pow_zero, one_mul] using
    (lucasU_lucasV_neg_p params 0)

-- At even indices only U changes sign; at odd indices only V does.
example : lucasU negParams 2 = -3 ∧ lucasV negParams 2 = 5 := by
  have hu : lucasU params 2 = 3 := by compute_lucas_terms params
  have hv : lucasV params 2 = 5 := by compute_lucas_terms params
  have h := lucasU_lucasV_neg_p params 2
  rw [hu, hv] at h
  exact h

example : lucasU negParams 3 = 7 ∧ lucasV negParams 3 = -9 := by
  have hu : lucasU params 3 = 7 := by compute_lucas_terms params
  have hv : lucasV params 3 = 9 := by compute_lucas_terms params
  have h := lucasU_lucasV_neg_p params 3
  rw [hu, hv] at h
  exact h

-- Negation can fix the first parameter, and the second parameter can be negative.
example : lucasU zeroPParams 3 = 2 ∧ lucasV zeroPParams 3 = 0 := by
  have hu : lucasU zeroPParams 3 = 2 := by compute_lucas_terms zeroPParams
  have hv : lucasV zeroPParams 3 = 0 := by compute_lucas_terms zeroPParams
  have h := lucasU_lucasV_neg_p zeroPParams 3
  rw [hu, hv] at h
  exact h

-- Positive Q: U starts at 1, 3, 7 and V at 2, 3, 5.
example : 0 < lucasU params 1 ∧ 0 < lucasV params 0 ∧
    |lucasU params 2| < |lucasU params 3| ∧ |lucasV params 1| < |lucasV params 2| ∧
    3 ≤ |lucasU params 3| := by
  compute_lucas_terms params

-- Negative Q: U can repeat 1 at indices 1 and 2; V can decrease from index 0 to 1.
example : lucasU negativeQ 1 = 1 ∧ lucasU negativeQ 2 = 1 ∧ lucasU negativeQ 3 = 3 ∧
    lucasV negativeQ 0 = 2 ∧ lucasV negativeQ 1 = 1 ∧ lucasV negativeQ 2 = 5 := by
  compute_lucas_terms negativeQ

example : |lucasU negativePQ 2| < |lucasU negativePQ 3| ∧
    |lucasV negativePQ 1| < |lucasV negativePQ 2| ∧ 3 ≤ |lucasU negativePQ 3| := by
  compute_lucas_terms negativePQ

example : |lucasU negParams 2| < |lucasU negParams 3| ∧
    |lucasV negParams 1| < |lucasV negParams 2| := by
  compute_lucas_terms negParams

-- The exceptional pair really fails the bound, while the strict increases still hold.
example : |lucasU fibonacciPair 3| = 2 ∧ |lucasU fibonacciPair 2| < |lucasU fibonacciPair 3| ∧
    |lucasV fibonacciPair 1| < |lucasV fibonacciPair 2| := by
  compute_lucas_terms fibonacciPair

example (n : ℕ) (hn : 1 ≤ n) : |lucasV negParams n| < |lucasV negParams (n + 1)| :=
  (lucas_abs_strictMono_of_discr_pos negParams (by decide) (by decide)).2.1 n hn
