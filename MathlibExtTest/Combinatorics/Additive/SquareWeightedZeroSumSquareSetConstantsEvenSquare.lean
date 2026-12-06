/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsEvenSquare

/-! # Tests for the square-weighted constants of even squares -/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsEvenSquare

-- The least even square: all three conclusions hold at `n = 4`.
example : (weightedConsecutiveDefiningSet 4 (squareSet 4)).Nonempty ∧
    weightedDavenport (zmodWeightReps (squareSet 4)) (ZMod 4) = 4 ∧
    weightedConsecutiveConstant 4 (squareSet 4) = 4 :=
  squareSet_constants_evenSquare 4 (by decide) ⟨2, rfl⟩ ⟨2, rfl⟩

-- A non-degenerate even square with several nonzero square weights: each conclusion at `n = 16`.
example : (weightedConsecutiveDefiningSet 16 (squareSet 16)).Nonempty :=
  (squareSet_constants_evenSquare 16 (by decide) ⟨8, rfl⟩ ⟨4, rfl⟩).1

example : weightedDavenport (zmodWeightReps (squareSet 16)) (ZMod 16) = 4 :=
  (squareSet_constants_evenSquare 16 (by decide) ⟨8, rfl⟩ ⟨4, rfl⟩).2.1

example : weightedConsecutiveConstant 16 (squareSet 16) = 4 :=
  (squareSet_constants_evenSquare 16 (by decide) ⟨8, rfl⟩ ⟨4, rfl⟩).2.2

-- Corollary: the square-weighted Davenport constant of `ℤ_16` is finite.
example : weightedDavenport (zmodWeightReps (squareSet 16)) (ZMod 16) ≠ ⊤ := by
  rw [(squareSet_constants_evenSquare 16 (by decide) ⟨8, rfl⟩ ⟨4, rfl⟩).2.1]
  decide

end MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsEvenSquare
