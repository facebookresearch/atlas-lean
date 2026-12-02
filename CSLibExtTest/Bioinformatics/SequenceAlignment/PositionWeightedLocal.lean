/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.SequenceAlignment.PositionWeightedLocal

/-! # Local affine alignment on an arbitrary alphabet -/

open Cslib.Bioinformatics.SequenceAlignment.PositionWeightedLocal

namespace CSLibExtTest.Bioinformatics.SequenceAlignment.PositionWeightedLocal

private def score (a b : Bool) : ℤ := if a = b then 3 else -5

-- Stopping locally excludes both mismatching ends and leaves one matched column.
private theorem internal_match : tableMax score (-4) (-1) [false, true, false] [true] = 3 ∧
    localTable score (-4) (-1) [false, true, false] [true] = 3 := by decide +kernel

-- A two-letter gap can be optimal under positive gap rewards, even against an empty sequence.
-- The boundary row and column must allow starts and stops, rather than being fixed at zero.
private theorem positive_gap : tableMax score 4 1 [] [true, false] = 5 ∧
    tableMax score 4 1 [true, false] [] = 5 ∧ tableMax score 4 1 [] [] = 0 := by decide +kernel

-- Only substitution scores depend on position. A later label must not be renumbered after a stop.
private theorem labeled_score :
    tableMax (fun (a b : Bool × ℕ) => if a.1 = b.1 then (a.2 : ℤ) else -9) (-4) (-1)
      [(false, 1), (true, 7)] [(true, 3)] = 7 := by decide +kernel

end CSLibExtTest.Bioinformatics.SequenceAlignment.PositionWeightedLocal
