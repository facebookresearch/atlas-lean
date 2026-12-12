/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.PerfectShuffle

/-!
# Tests for perfect shuffle and even-position projection
-/

namespace Cslib.Language.PerfectShuffleTests

variable {α : Type*}

private theorem mem_singletons (x y w : List α) :
    w ∈ perfectShuffle {x} {y} ↔ x.length = y.length ∧ x.interleave y = w := by
  change (∃ u ∈ ({x} : Set (List α)), ∃ v ∈ ({y} : Set (List α)),
    u.length = v.length ∧ u.interleave v = w) ↔ _
  simp

-- Distinct three-letter inputs contribute one bit apiece at each pair of positions.
example : [true, false, false, false, true, true] ∈
    perfectShuffle {[true, false, true]} {[false, false, true]} := by
  rw [mem_singletons]
  simp

-- The empty shuffle exists even over the empty alphabet.
example : ([] : List Empty) ∈ perfectShuffle {[]} {[]} := by simp [mem_singletons]

-- The right word may not go first; nor may one word run ahead of the other.
example : [false, true] ∉ perfectShuffle {[true]} {[false]} := by simp [mem_singletons]
example : [true, true, false, false] ∉ perfectShuffle {[true, true]} {[false, false]} := by
  simp [mem_singletons]

-- Although List.interleave appends an unmatched suffix, the language operation rejects it.
example : [true, false] ∉ perfectShuffle {[true, false]} {[]} := by simp [mem_singletons]

example : evenPositions "MARBLES".toList = "ABE".toList := by decide
example : evenPositions ([] : List Empty) = [] := rfl
example (a b c : α) : evenPositions [a, b, c] = [b] := rfl

-- An unpaired final input letter can lead to acceptance without adding an output letter.
example (a : α) : [] ∈ evenPositions '' ({[a]} : Language α) := ⟨[a], rfl, rfl⟩
example (a b c : α) : [b] ∈ evenPositions '' ({[a, b, c]} : Language α) :=
  ⟨[a, b, c], rfl, rfl⟩
example (a b c : α) : [a, b, c] ∈ evenPositions ⁻¹' ({[b]} : Language α) := rfl
example (a b : α) : [a, b] ∉ evenPositions ⁻¹' ({[]} : Language α) := by
  change [b] ≠ []
  simp

example (L K : Language α) (hL : L.IsRegular) (hK : K.IsRegular) :
    (perfectShuffle L K).IsRegular ∧ Language.IsRegular (evenPositions '' L) ∧
      Language.IsRegular (evenPositions ⁻¹' L) :=
  ⟨IsRegular.perfectShuffle hL hK, IsRegular.evenPositions_image hL,
    IsRegular.evenPositions_preimage hL⟩

end Cslib.Language.PerfectShuffleTests
