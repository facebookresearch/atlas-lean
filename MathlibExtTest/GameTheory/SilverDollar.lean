/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SilverDollar

open MathlibExt.GameTheory.SilverDollar MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.SilverDollar

-- A packed strip: no slide can reach or jump over an occupied square.
example : slides [2, 1, 0] = ∅ ∧ gapXor ([] : List ℕ) = 0 := by decide

-- A legal slide of the left coin can *increase* the value of the pair.
example : [9, 4] ∈ slides [9, 6] ∧ gapXor [9, 6] = 2 ∧ gapXor [9, 4] = 4 := by decide

-- A jump, a collision, and a two-coin change cannot be single slides.
example : [6, 4, 1] ∉ slides [10, 6, 1] ∧ [6, 6, 1] ∉ slides [10, 6, 1] ∧
    [9, 5, 1] ∉ slides [10, 6, 1] := by decide

-- Odd length: the nonzero contribution from the unpaired coin matters.
example : Equiv (game [12, 8, 5]) (nimHeap 6) := equiv_nimHeap_gapXor _ (by decide)

-- From two unequal gaps, close the rightmost gap to match the other one.
example : [11, 7, 5, 1] ∈ slides [14, 7, 5, 1] ∧
    IsP (game [11, 7, 5, 1]) [11, 7, 5, 1] := by
  exact ⟨by decide, (losing_iff_and_winning_slide _ (by decide)).1.mpr (by decide)⟩

#print axioms MathlibExt.GameTheory.SilverDollar.equiv_nimHeap_gapXor

end MathlibExtTest.GameTheory.SilverDollar
