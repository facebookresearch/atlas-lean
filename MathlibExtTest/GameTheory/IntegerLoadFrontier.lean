/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.IntegerLoadFrontier
import Mathlib.Tactic

open MathlibExt.GameTheory.IntegerLoadFrontier

namespace MathlibExtTest.IntegerLoadFrontier

-- A half-integer center has two maximizing integer loads.
example : Certifies (11 / 5) (1 / 5) ∧ ¬ Certifies (21 / 10) (1 / 5) := by
  norm_num [coefficient_frontier]

-- For the published coefficients precisely two nonzero pairs are tight, in the order
-- (comparison load, current load); (0,0) is also tight.
example (n m : ℕ) : (n : ℝ) * (m + 1) = 5 / 3 * n ^ 2 + 1 / 3 * m ^ 2 ↔
    (n = 0 ∧ m = 0) ∨ (n = 1 ∧ (m = 1 ∨ m = 2)) := by
  have h := tight_iff (1 / 3) (by norm_num) (by norm_num) 1 (by constructor <;> norm_num) n m
  norm_num at h
  rw [h]; constructor
  · rintro (z | ⟨hn, lo, hi⟩)
    · exact Or.inl z
    · have a : (1 : ℝ) ≤ m := by linarith
      have b : (m : ℝ) ≤ 2 := by linarith
      have low : 1 ≤ m := by exact_mod_cast a
      have high : m ≤ 2 := by exact_mod_cast b
      exact Or.inr ⟨hn, by omega⟩
  · rintro (z | ⟨hn, rfl | rfl⟩)
    · exact Or.inl z
    · right; exact ⟨hn, by norm_num, by norm_num⟩
    · right; exact ⟨hn, by norm_num, by norm_num⟩

-- A zero current-load coefficient never works, even if the other coefficient is large.
example : ¬ Certifies 1000 0 ∧ Certifies 1 20 := by norm_num [coefficient_frontier]

-- With a real opposing load 3/2, the very same 5/3,1/3 inequality fails at one unit of
-- comparison load. The integer hypothesis is mathematically significant.
example : (5 / 3 : ℝ) + 1 / 3 * (3 / 2) ^ 2 < 3 / 2 + 1 := by norm_num

end MathlibExtTest.IntegerLoadFrontier
