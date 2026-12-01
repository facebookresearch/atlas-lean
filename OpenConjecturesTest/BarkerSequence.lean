/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import OpenConjectures.Combinatorics.BarkerSequence.Statement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! External source interfaces and concrete boundary checks. -/

namespace OpenConjecturesTest.BarkerSequence

open OpenConjectures.Combinatorics.BarkerSequence

/-- Willms starts at length greater than one; the two extra lengths do not change the bound. -/
theorem source_length_domain : conjecture ↔
    ∀ a : List ℤ, 1 < a.length → IsBarkerSequence a → a.length ≤ 13 := by
  constructor
  · intro h a _ ha
    exact h a ha
  · intro h a ha
    by_cases hn : 1 < a.length
    · exact h a hn ha
    · omega

/-- For length four, the source sum at lag one contains exactly three products. -/
theorem source_lag_one (a b c d : ℤ) :
    aperiodicAutocorrelation [a, b, c, d] 1 = a * b + b * c + c * d := by
  simp [aperiodicAutocorrelation]
  ring

example : aperiodicAutocorrelation [1, 1, 1, -1] 0 = 4 := by decide
example : aperiodicAutocorrelation [1, 1, 1, -1] 1 = 1 := by decide
example : aperiodicAutocorrelation [1, 1, 1, -1] 4 = 0 := by decide
example : IsBarkerSequence [] := by simp [IsBarkerSequence]
example : IsBarkerSequence [1] := by
  constructor
  · simp
  · intro k hk hl
    simp at hl
    omega
example : IsBarkerSequence [-1] := by
  constructor
  · simp
  · intro k hk hl
    simp at hl
    omega
example : ¬ IsBarkerSequence [0] := by simp [IsBarkerSequence]
example : IsBarkerSequence [1, -1] := by
  constructor
  · simp
  · intro k hk hl
    have he : k = 1 := by
      simp at hl
      omega
    subst k
    norm_num [aperiodicAutocorrelation]

end OpenConjecturesTest.BarkerSequence
