/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.InversionSequenceEightPatterns
import MathlibExt.Combinatorics.Enumerative.MotzkinTriangle

/-! # The eight-pattern series and its extra endings -/

namespace MathlibExtTest.InversionSequenceEightPatterns

open MetaMathlibExt PowerSeries

private abbrev eight : Set (Fin 3 → ℕ) :=
  {![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0],
    ![2, 0, 1], ![2, 1, 0]}

example : 2 * X ^ 2 * (1 + X) * invSeqAvoidGF eight =
    2 - 2 * X - 5 * X ^ 2 - X ^ 3 - (2 - X ^ 2) * motzkinSquareRoot := by
  apply invSeqAvoidGF_000_100_101_102_110_120_201_210 _ motzkinSquareRoot_isSquareRoot.2
  rw [pow_two, motzkinSquareRoot_isSquareRoot.1, motzkinDiscriminant, map_one]
  rfl

-- The terminal 121 in 00121 is allowed: the prefix maximum 1 occurred just once.
private def freshRepeat : Fin 5 → ℕ := ![0, 0, 1, 2, 1]

example : (∀ i, freshRepeat i ≤ i) ∧ InvSeqContainsPattern freshRepeat ![0, 1, 0] ∧
    ∀ p ∈ eight, ¬ InvSeqContainsPattern freshRepeat p := by
  simp only [eight, Set.forall_mem_insert, Set.forall_mem_singleton,
    invSeqContainsPattern_iff_exists_indices, InvSeqPatternSameOrder]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

-- Changing the second entry to 1 makes the terminal return create a forbidden 000.
example : InvSeqContainsPattern (![0, 1, 1, 2, 1] : Fin 5 → ℕ) ![0, 0, 0] := by
  rw [invSeqContainsPattern_iff_exists_indices]
  exact ⟨1, 2, 4, by decide, by decide, by unfold InvSeqPatternSameOrder; decide⟩

end MathlibExtTest.InversionSequenceEightPatterns
