/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.IntervalCases
import OpenConjectures.NumberTheory.OeisA153330.Statement

open OpenConjectures.NumberTheory.OeisA153330

private theorem steps_one : Nat.collatzStoppingTime 1 = some 0 := by
  have h : IsLeast {k : ℕ | Nat.collatzIterate k 1 = 1} 0 := ⟨rfl, by simp [lowerBounds]⟩
  simp only [Nat.collatzStoppingTime, show (1 : ℕ) ≠ 0 by decide, ite_false]
  rw [ite_eq_left ⟨0, rfl⟩, h.csInf_eq]
private theorem steps_three : Nat.collatzStoppingTime 3 = some 7 := by
  have h : IsLeast {k : ℕ | Nat.collatzIterate k 3 = 1} 7 := by
    constructor
    · rfl
    · intro k hk
      by_contra! hlt
      interval_cases k <;> revert hk <;> decide
  simp only [Nat.collatzStoppingTime, show (3 : ℕ) ≠ 0 by decide, ite_false]
  rw [ite_eq_left ⟨7, rfl⟩, h.csInf_eq]
private theorem steps_four : Nat.collatzStoppingTime 4 = some 2 := by
  have h : IsLeast {k : ℕ | Nat.collatzIterate k 4 = 1} 2 := by
    constructor
    · rfl
    · intro k hk
      by_contra! hlt
      interval_cases k <;> revert hk <;> decide
  simp only [Nat.collatzStoppingTime, show (4 : ℕ) ≠ 0 by decide, ite_false]
  rw [ite_eq_left ⟨2, rfl⟩, h.csInf_eq]
example : a 0 = none := by rfl
example : a 3 = some (-5) := by
  rw [a, ite_eq_right (by decide), steps_four, steps_three]
  rfl

example (h : exceptionalOccurrences) : 2 ∉ indices 1 := by
  rw [h.1]
  simp
example (h : exceptionalOccurrences) : 5 ∈ indices 3 := by rw [h.2.2.2]; simp


example (h : zerosMajority) :
    0 < Filter.atTop.liminf (fun n : ℕ =>
      (((Finset.Icc 1 n).filter (fun i => a i = some 0)).card : ℝ)/(n:ℝ)) := by
  exact lt_trans (by norm_num : (0 : ℝ) < 1/2) h

-- The literal integer-coefficient reading is universally true, hence no open target is retained.
example (v : ℤ) : ∃ x y : ℤ, v = 5*x + 8*y := by
  exact ⟨5*v, -3*v, by ring⟩


private theorem steps_two : Nat.collatzStoppingTime 2 = some 1 := by
  have h : IsLeast {k : ℕ | Nat.collatzIterate k 2 = 1} 1 := by
    constructor
    · rfl
    · intro k hk
      by_contra! hlt
      interval_cases k; revert hk; decide
  simp only [Nat.collatzStoppingTime, show (2 : ℕ) ≠ 0 by decide, ite_false]
  rw [ite_eq_left ⟨1, rfl⟩, h.csInf_eq]
example : a 2 = some 6 := by
  rw [a, ite_eq_right (by decide), steps_three, steps_two]
  rfl
example : 2 ∈ indices 6 := by
  constructor
  · decide
  · rw [a, ite_eq_right (by decide), steps_three, steps_two]
    rfl
example (h : exceptionalOccurrences) : a 2 = some 6 := by
  have hm : 2 ∈ indices 6 := by rw [h.2.1]; simp
  exact hm.2
