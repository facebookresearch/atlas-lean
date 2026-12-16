/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsKnottExpansionCountLucasNumber

/-!
# Tests for the number of Knott expansions of Lucas numbers
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiRepresentationsKnottExpansionCountLucasNumber

open MetaMathlibExt

-- Even index, `n = 2`: `L₄ = 7` has five Knott expansions.
example : knottExpansionCount 7 = 5 := by
  have h := (knottExpansionCount_lucasNumber 2 (by norm_num)).1
  rwa [show lucasNumber (2 * 2) = 7 from rfl] at h

-- Odd index, `n = 2`: `L₅ = 11` has five Knott expansions.
example : knottExpansionCount 11 = 5 := by
  have h := (knottExpansionCount_lucasNumber 2 (by norm_num)).2
  rwa [show lucasNumber (2 * 2 + 1) = 11 from rfl] at h

-- Even index, `n = 3`: `L₆ = 18` has seven Knott expansions.
example : knottExpansionCount 18 = 7 := by
  have h := (knottExpansionCount_lucasNumber 3 (by norm_num)).1
  rwa [show lucasNumber (2 * 3) = 18 from rfl] at h

-- Odd index, `n = 3`: `L₇ = 29` has seven Knott expansions.
example : knottExpansionCount 29 = 7 := by
  have h := (knottExpansionCount_lucasNumber 3 (by norm_num)).2
  rwa [show lucasNumber (2 * 3 + 1) = 29 from rfl] at h

-- Corollary: the consecutive Lucas numbers `L₂ₙ` and `L₂ₙ₊₁` have equally many Knott expansions.
example (n : ℕ) (hn : 1 ≤ n) :
    knottExpansionCount (lucasNumber (2 * n)) =
      knottExpansionCount (lucasNumber (2 * n + 1)) := by
  obtain ⟨h₁, h₂⟩ := knottExpansionCount_lucasNumber n hn
  rw [h₁, h₂]

-- Corollary: passing from `L₂ₙ` to `L₂ₙ₊₂` adds exactly two Knott expansions.
example (n : ℕ) (hn : 1 ≤ n) :
    knottExpansionCount (lucasNumber (2 * (n + 1))) =
      knottExpansionCount (lucasNumber (2 * n)) + 2 := by
  rw [(knottExpansionCount_lucasNumber (n + 1) (by omega)).1,
    (knottExpansionCount_lucasNumber n hn).1]
  ring

-- Corollary: the number of Knott expansions of `L₂ₙ₊₁` is odd.
example (n : ℕ) (hn : 1 ≤ n) : Odd (knottExpansionCount (lucasNumber (2 * n + 1))) :=
  ⟨n, (knottExpansionCount_lucasNumber n hn).2⟩

end MathlibExtTest.NumberTheory.Digits.BasePhiRepresentationsKnottExpansionCountLucasNumber
