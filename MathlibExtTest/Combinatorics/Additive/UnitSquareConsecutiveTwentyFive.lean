/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.UnitSquareConsecutiveTwentyFive
import MathlibExt.Combinatorics.Additive.UnitSquareWeightsTwentyFive

open Finset MetaMathlibExt

-- The first pair lifts: 1 and 6 agree modulo 5 but their difference is not zero modulo 25.
example : HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25)
    (![1, 6, 10, 2, 12, 18, 3, 9, 20] : Fin 9 → ZMod 25) := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨0, 1, by decide,
    (exists_unitSquareWeightedSum_zero_twentyFive_iff _ _).mpr ⟨fun i => i == 0, ?_⟩⟩
  decide

-- This block is detected on the quotients: 1 - 2 + 1 = 0 modulo 5.
example : HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25)
    (![5, 10, 5, 1, 2, 3, 4, 6, 7] : Fin 9 → ZMod 25) := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨0, 2, by decide,
    (exists_unitSquareWeightedSum_zero_twentyFive_iff _ _).mpr ⟨fun i => i == 1, ?_⟩⟩
  decide

-- Change both units by 5 and check the obstruction directly from their residues and the quotients.
example : ¬ HasConsecutiveWeightedZeroSumSubseq (unitSquareSet 25)
    (![5, 10, 6, 5, 10, 7, 5, 10] : Fin 8 → ZMod 25) := by
  apply not_hasConsecutiveUnitSquareWeightedZeroSum_of_separated_pairs
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

-- Client: the constant gives a forcing length of nine.
example : 9 ∈ weightedConsecutiveDefiningSet 25 (unitSquareSet 25) :=
  ((weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mp
    weightedConsecutiveConstant_unitSquares_twentyFive.2).1
