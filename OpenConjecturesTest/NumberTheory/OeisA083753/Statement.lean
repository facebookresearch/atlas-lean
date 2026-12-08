/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA083753.Statement

open OpenConjectures.NumberTheory.OeisA083753



example : IsDecimalPalindrome 121 := by decide
example : ¬ IsDecimalPalindrome 120 := by decide
example : IsDecimalPalindrome 1 := by decide

example (h : noHighPowerPalindrome) : ¬ ∃ x : ℕ, 121 = x^5 := h 121 5 (by decide) (by decide) (by decide)
example : ∃ x : ℕ, 1 = x^5 := ⟨1, rfl⟩


example : IsDecimalPalindrome 0 := by decide
example : ∃ x : ℕ, 0 = x^5 := ⟨0, rfl⟩


example : IsDecimalPalindrome 14641 := by decide
example : ∃ x : ℕ, 14641 = x^4 := ⟨11, by decide⟩
example : noHighPowerPalindrome ↔
    ∀ m k : ℕ, 1 < m → IsDecimalPalindrome m → 5 ≤ k →
      ¬ ∃ x : ℕ, m = x^k := Iff.rfl
