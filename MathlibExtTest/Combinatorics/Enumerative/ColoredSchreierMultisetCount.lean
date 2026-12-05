/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ColoredSchreierMultisetCount

open MetaMathlibExt

-- At n = 5, the singleton and the two colors of 4 give the three choices.
example : coloredSchreierMultisetCount 2 2 5 =
    (∑ k ∈ Finset.Icc 1 ((5 * 2 + 1) / (2 * 2 + 1)), ((5 - k * 2) * 2).choose (k - 1)) ∧
    coloredSchreierMultisetCount 2 2 5 = 3 := by
  simp only [coloredSchreierMultisetCount_eq_sum_powersetCard _ _ (by decide : 1 ≤ (2 : ℕ))]
  decide

-- At the recurrence threshold n = 6, the term at n = 1 vanishes (1 < p).
example : coloredSchreierMultisetCount 2 2 6 =
    (∑ i ∈ Finset.range 3, (2 : ℕ).choose i * coloredSchreierMultisetCount 2 2 (6 - 1 - i * 2)) ∧
    coloredSchreierMultisetCount 2 2 6 = 5 := by
  simp only [coloredSchreierMultisetCount_eq_sum_powersetCard _ _ (by decide : 1 ≤ (2 : ℕ))]
  decide

-- At n = 7 all three terms contribute: 5 + 2 * 1 + 1 = 8.
example : coloredSchreierMultisetCount 2 2 7 =
    (∑ i ∈ Finset.range 3, (2 : ℕ).choose i * coloredSchreierMultisetCount 2 2 (7 - 1 - i * 2)) ∧
    coloredSchreierMultisetCount 2 2 7 = 8 := by
  simp only [coloredSchreierMultisetCount_eq_sum_powersetCard _ _ (by decide : 1 ≤ (2 : ℕ))]
  decide

example : coloredSchreierMultisetCount 2 2 6 =
    ∑ i ∈ Finset.range 3, (2 : ℕ).choose i * coloredSchreierMultisetCount 2 2 (6 - 1 - i * 2) :=
  (coloredSchreierMultisetCount_formula_and_recurrence (by decide) (by decide)).2 6 (by decide)

-- At n = 5 the three choices are the singleton and the two colors of 4.
-- Independently, b₉ = b₈ + b₄ = (b₇ + b₃) + b₄ = 3.
example : coloredSchreierMultisetCount 2 2 5 = 3 ∧ schreierParentB 2 2 9 = 3 := by
  constructor
  · rw [coloredSchreierMultisetCount_eq_sum_powersetCard _ _ (by decide : 1 ≤ (2 : ℕ))]
    decide
  · rw [schreierParentB_rec (n := 9) (by decide)]
    change schreierParentB 2 2 8 + schreierParentB 2 2 4 = 3
    rw [schreierParentB_rec (n := 8) (by decide)]
    change schreierParentB 2 2 7 + schreierParentB 2 2 3 + schreierParentB 2 2 4 = 3
    rw [schreierParentB_rec (n := 7) (by decide)]
    change schreierParentB 2 2 6 + schreierParentB 2 2 2 + schreierParentB 2 2 3 +
      schreierParentB 2 2 4 = 3
    rw [schreierParentB_rec (n := 6) (by decide)]
    change schreierParentB 2 2 5 + schreierParentB 2 2 1 + schreierParentB 2 2 2 +
      schreierParentB 2 2 3 + schreierParentB 2 2 4 = 3
    rw [schreierParentB_of_mem (n := 5) (by decide) (by decide),
      schreierParentB_of_le (n := 1) (by decide), schreierParentB_of_le (n := 2) (by decide),
      schreierParentB_of_mem (n := 3) (by decide) (by decide),
      schreierParentB_of_mem (n := 4) (by decide) (by decide)]

-- When n < p, both counts vanish, including the earliest positive index n = 1.
example : coloredSchreierMultisetCount 2 2 1 = 0 ∧ schreierParentB 2 2 1 = 0 := by
  constructor
  · rw [coloredSchreierMultisetCount_eq_sum_powersetCard _ _ (by decide : 1 ≤ (2 : ℕ))]
    decide
  · exact schreierParentB_of_le (by decide)

example : coloredSchreierMultisetCount 2 2 5 = schreierParentB 2 2 9 :=
  coloredSchreierMultisetCount_eq_schreierParentB (n := 5) (by decide) (by decide) (by decide)
