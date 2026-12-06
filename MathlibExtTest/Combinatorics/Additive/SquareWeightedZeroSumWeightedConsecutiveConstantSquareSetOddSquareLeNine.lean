/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLeNine
import Mathlib.Tactic.NormNum

/-!
# Tests for the consecutive square-weighted bound for odd squares

Check the bound at the squares of three odd primes, a higher even prime power, and
an odd square with two distinct prime factors.
-/

namespace MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLeNine

open MetaMathlibExt

example : weightedConsecutiveConstant 9 (squareSet 9) ≤ 9 := by
  exact weightedConsecutiveConstant_squareSet_oddSquare_le_nine 9 (by norm_num)
    ⟨4, by norm_num⟩ ⟨3, by norm_num⟩

example : weightedConsecutiveConstant 25 (squareSet 25) ≤ 9 := by
  exact weightedConsecutiveConstant_squareSet_oddSquare_le_nine 25 (by norm_num)
    ⟨12, by norm_num⟩ ⟨5, by norm_num⟩

example : weightedConsecutiveConstant 49 (squareSet 49) ≤ 9 := by
  exact weightedConsecutiveConstant_squareSet_oddSquare_le_nine 49 (by norm_num)
    ⟨24, by norm_num⟩ ⟨7, by norm_num⟩

example : weightedConsecutiveConstant 81 (squareSet 81) ≤ 9 := by
  exact weightedConsecutiveConstant_squareSet_oddSquare_le_nine 81 (by norm_num)
    ⟨40, by norm_num⟩ ⟨9, by norm_num⟩

example : weightedConsecutiveConstant 225 (squareSet 225) ≤ 9 := by
  exact weightedConsecutiveConstant_squareSet_oddSquare_le_nine 225 (by norm_num)
    ⟨112, by norm_num⟩ ⟨15, by norm_num⟩

end MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLeNine
