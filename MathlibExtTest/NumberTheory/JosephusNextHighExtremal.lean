/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.JosephusExtremalTwoMulSub

/-! # Tests for the next high extremal point of the Josephus function -/

open MetaMathlibExt MathlibExt.NumberTheory.JosephusWanted

-- Compute the values from Euler's recurrence, without the high-extremal formulas.
private theorem three_values : josephus 3 3 = 2 ∧ josephus 3 4 = 1 ∧
    josephus 3 5 = 4 ∧ josephus 3 6 = 1 := by
  have h1 := josephus_one 3 (by decide)
  have h2 := josephus_succ 3 1 (by decide) (by decide)
  norm_num [h1] at h2
  have h3 := josephus_succ 3 2 (by decide) (by decide)
  norm_num [h2] at h3
  have h4 := josephus_succ 3 3 (by decide) (by decide)
  norm_num [h3] at h4
  have h5 := josephus_succ 3 4 (by decide) (by decide)
  norm_num [h4] at h5
  have h6 := josephus_succ 3 5 (by decide) (by decide)
  norm_num [h5] at h6
  exact ⟨h3, h4, h5, h6⟩

private theorem four_values : josephus 4 6 = 5 ∧ josephus 4 7 = 2 ∧
    josephus 4 8 = 6 ∧ josephus 4 9 = 1 := by
  have h1 := josephus_one 4 (by decide)
  have h2 := josephus_succ 4 1 (by decide) (by decide)
  norm_num [h1] at h2
  have h3 := josephus_succ 4 2 (by decide) (by decide)
  norm_num [h2] at h3
  have h4 := josephus_succ 4 3 (by decide) (by decide)
  norm_num [h3] at h4
  have h5 := josephus_succ 4 4 (by decide) (by decide)
  norm_num [h4] at h5
  have h6 := josephus_succ 4 5 (by decide) (by decide)
  norm_num [h5] at h6
  have h7 := josephus_succ 4 6 (by decide) (by decide)
  norm_num [h6] at h7
  have h8 := josephus_succ 4 7 (by decide) (by decide)
  norm_num [h7] at h8
  have h9 := josephus_succ 4 8 (by decide) (by decide)
  norm_num [h8] at h9
  exact ⟨h6, h7, h8, h9⟩

-- No borrow: 3 and 5 have low successors, but 4 does not. The line rises by 3 from 4 to 5.
example :
    let r : ℕ := 3 % 2
    let c : ℕ := if (r : ℤ) < 3 - 2 - 3 + josephus 3 3 then 1 else 0
    let next : ℕ := (3 * (3 + 1) - (r + 1)) / 2 - c
    c = 0 ∧ next = 5 ∧
      1 ≤ josephus 3 4 ∧ josephus 3 4 ≤ 2 ∧ 2 < josephus 3 5 ∧
      1 ≤ josephus 3 (next + 1) ∧ josephus 3 (next + 1) ≤ 2 ∧
      (josephus 3 next : ℤ) = 2 - 3 + josephus 3 3 + 3 * ((2 * 3 - josephus 3 3 - 1) / 2) ∧
      (josephus 3 4 : ℤ) = 3 * (4 - (next : ℤ)) + josephus 3 next := by
  obtain ⟨h3, h4, h5, h6⟩ := three_values
  dsimp
  norm_num [h3, h4, h5, h6]

-- One borrow: 6 and 8 have low successors, but 7 does not. The line rises by 4 from 7 to 8.
example :
    let r : ℕ := 6 % 3
    let c : ℕ := if (r : ℤ) < 4 - 2 - 6 + josephus 4 6 then 1 else 0
    let next : ℕ := (4 * (6 + 1) - (r + 1)) / 3 - c
    c = 1 ∧ next = 8 ∧
      1 ≤ josephus 4 7 ∧ josephus 4 7 ≤ 3 ∧ 3 < josephus 4 8 ∧
      1 ≤ josephus 4 (next + 1) ∧ josephus 4 (next + 1) ≤ 3 ∧
      (josephus 4 next : ℤ) = 3 - 6 + josephus 4 6 + 4 * ((2 * 6 - josephus 4 6 - 2) / 3) ∧
      (josephus 4 7 : ℤ) = 4 * (7 - (next : ℤ)) + josephus 4 next := by
  obtain ⟨h6, h7, h8, h9⟩ := four_values
  dsimp
  norm_num [h6, h7, h8, h9]

-- Public API client: get the initial high extremal point from Corollary 7.
example : IsHighExtremal 3 5 := by
  obtain ⟨h3, h4, -, -⟩ := three_values
  have hle : josephus 3 (2 * 3 - 2) ≤ 3 - 1 := by change josephus 3 4 ≤ 2; norm_num [h4]
  have hh := ((extremal_two_mul_sub 3 (by decide)).1 hle).1
  have hnext := (josephus_next_high_extremal 3 3 (by decide) (by decide) hh).2.1
  norm_num [h3] at hnext
  exact hnext
