/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for dilation of continuous Turán numbers

Three equally spaced points test both integral and fractional dilation factors and nested
ceilings. A planar antidiagonal tests the dimension-dependent multiplier.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxDDilateLe

open MetaMathlibExt

private def threePoints : Set (Fin 1 → ℝ) :=
  {fun _ => 0, fun _ => 1, fun _ => 2}

private theorem threePoints_gap :
    ∀ i, ∀ p ∈ threePoints, ∀ p' ∈ threePoints, p i < p' i →
      (∀ r ∈ threePoints, ¬ (p i < r i ∧ r i < p' i)) →
        (1 : ℝ) ≤ p' i - p i ∧ p' i - p i ≤ 1 := by
  intro i p hp p' hp' hlt hnone
  simp only [threePoints, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hp'
  rcases hp with rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl <;>
    norm_num at hlt
  all_goals norm_num
  exact hnone (fun _ => 1) (by simp [threePoints]) (by norm_num)

example : opxD 1 10 ((fun p => (2 : ℝ) • p) '' threePoints) ≤
    3 * opxD 1 4 threePoints := by
  have h := opxD_dilate_le (P := threePoints) (by simp [threePoints])
    (c₁ := 1) (c₂ := 1) (q := 2) (n := 10)
    (by norm_num) (by norm_num) (by norm_num) threePoints_gap
  norm_num at h ⊢
  exact h

example : opxD 1 (19 / 2) ((fun p => (3 / 2 : ℝ) • p) '' threePoints) ≤
    3 * opxD 1 4 threePoints := by
  have h := opxD_dilate_le (P := threePoints) (by simp [threePoints])
    (c₁ := 1) (c₂ := 1) (q := 3 / 2) (n := 19 / 2)
    (by norm_num) (by norm_num) (by norm_num) threePoints_gap
  norm_num at h ⊢
  exact h

private def antidiagonal : Set (Fin 2 → ℝ) := {![0, 1], ![1, 0]}

private theorem antidiagonal_gap :
    ∀ i, ∀ p ∈ antidiagonal, ∀ p' ∈ antidiagonal, p i < p' i →
      (∀ r ∈ antidiagonal, ¬ (p i < r i ∧ r i < p' i)) →
        (1 : ℝ) ≤ p' i - p i ∧ p' i - p i ≤ 1 := by
  intro i p hp p' hp' hlt _
  simp only [antidiagonal, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hp'
  rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;>
    fin_cases i <;> norm_num at hlt
  all_goals norm_num

example : opxD 2 10 ((fun p => (2 : ℝ) • p) '' antidiagonal) ≤
    9 * opxD 2 4 antidiagonal := by
  have h := opxD_dilate_le (P := antidiagonal) (by simp [antidiagonal])
    (c₁ := 1) (c₂ := 1) (q := 2) (n := 10)
    (by norm_num) (by norm_num) (by norm_num) antidiagonal_gap
  norm_num at h ⊢
  exact h

end MathlibExtTest.Combinatorics.ContinuousTuranOpxDDilateLe
