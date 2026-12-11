/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DisjunctiveRadoNegative

/-! # Tests for the disjunctive Rado number with a very negative right-hand side -/

open MathlibExt.Combinatorics.DisjunctiveRadoWanted

-- `m = 3`, `a = 3`, `c = 0 ≤ -a(a-3)/2 = 0`: `x₁ + 3 x₂ - x₃ = 0` has Rado number
-- `(3 + 3)(3 - 0) + 1 = 19`.
example : IsLeast (disjRadoSet 3 3 {0}) 19 := by
  simpa using isLeast_disjRadoSet_single 3 3 0 (by decide) (by decide) (by decide)
    (Or.inl ⟨rfl, by decide⟩)

-- `m = a = 4`, `a' = 5`, `c = -17 < -(5 + 3)(4 - 2) = -16`: the Rado number is
-- `(5 + 3)(5 + 17) + 1 = 177`, and `176` does not work.
example : (177 : ℕ) ∈ disjRadoSet 4 4 {-17} ∧ 176 ∉ disjRadoSet 4 4 {-17} := by
  have h : IsLeast (disjRadoSet 4 4 {-17}) 177 := by
    simpa using isLeast_disjRadoSet_single 4 4 (-17) (by decide) (by decide) (by decide)
      (Or.inr ⟨by decide, by decide⟩)
  exact ⟨h.1, fun h₂ => (by decide : ¬ (177 : ℕ) ≤ 176) (h.2 h₂)⟩

-- `m = 5 ≥ a + 2` with `a = 3`, `a' = 5`, `c = -9 < -(5 + 3)(3 - 2) = -8`: the Rado number is
-- `(5 + 3)(5 + 9) + 1 = 113`.
example : IsLeast (disjRadoSet 5 3 {-9}) 113 := by
  simpa using isLeast_disjRadoSet_single 3 5 (-9) (by decide) (by decide) (by decide)
    (Or.inr ⟨by decide, by decide⟩)
