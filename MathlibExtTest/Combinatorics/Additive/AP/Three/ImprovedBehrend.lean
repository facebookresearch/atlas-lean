/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Combinatorics.Additive.AP.Three.ImprovedBehrend

/-!
# Tests for the improved Behrend bound
-/

/-- A client can choose a positive error and obtain a threshold for the interval `[1, N]`. -/
example : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) * (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (24 / 7)) + 1 / 100) *
      Real.sqrt (Real.logb 2 N)) ≤ (addRothNumber (Finset.Icc 1 N) : ℝ) := by
  simpa only [addRothNumber_Icc_one] using
    ImprovedBehrend.roth_lower_bound (1 / 100) (by norm_num)

/-- At zero the closed interval is empty, and at one it includes the upper endpoint. -/
example : rothNumberNat 0 = 0 ∧ rothNumberNat 1 = 1 := by
  constructor
  · rw [← addRothNumber_Icc_one]
    simp
  · rw [← addRothNumber_Icc_one]
    simp

/-- The leading constant leaves room to choose a strictly positive error. -/
example : ∃ ε : ℝ, 0 < ε ∧
    2 * Real.sqrt (Real.logb 2 (24 / 7)) + ε < 2 * Real.sqrt 2 := by
  obtain ⟨c, h₁, h₂⟩ := exists_between ImprovedBehrend.leading_constant_lt_behrend
  refine ⟨c - 2 * Real.sqrt (Real.logb 2 (24 / 7)), sub_pos.mpr h₁, ?_⟩
  linarith
