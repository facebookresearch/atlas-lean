/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetSquareOddSquarefree
import Mathlib.Data.Nat.Squarefree

/-!
# Tests for consecutive square weights modulo odd squarefree squares

Check both conclusions for the squares of three odd primes and a composite
squarefree root. Also check that length nine forces a block modulo 225 and
that some length-eight sequence has no such block.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 39.
-/

namespace MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetSquareOddSquarefree

open MetaMathlibExt

private theorem squarefree_fifteen : Squarefree (15 : ℕ) := by
  change Squarefree ((3 : ℕ) * 5)
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
    ⟨((Nat.irreducible_iff_nat_prime 3).mpr (by decide : Nat.Prime 3)).squarefree,
      ((Nat.irreducible_iff_nat_prime 5).mpr (by decide : Nat.Prime 5)).squarefree⟩

example : (weightedConsecutiveDefiningSet 9 (squareSet 9)).Nonempty ∧
    weightedConsecutiveConstant 9 (squareSet 9) = 9 := by
  exact weightedConsecutiveConstant_squareSet_square_oddSquarefree 9 3
    (by decide) (by decide) (by decide)
    (((Nat.irreducible_iff_nat_prime 3).mpr (by decide : Nat.Prime 3)).squarefree)

example : (weightedConsecutiveDefiningSet 25 (squareSet 25)).Nonempty ∧
    weightedConsecutiveConstant 25 (squareSet 25) = 9 := by
  exact weightedConsecutiveConstant_squareSet_square_oddSquarefree 25 5
    (by decide) (by decide) (by decide)
    (((Nat.irreducible_iff_nat_prime 5).mpr (by decide : Nat.Prime 5)).squarefree)

example : (weightedConsecutiveDefiningSet 49 (squareSet 49)).Nonempty ∧
    weightedConsecutiveConstant 49 (squareSet 49) = 9 := by
  exact weightedConsecutiveConstant_squareSet_square_oddSquarefree 49 7
    (by decide) (by decide) (by decide)
    (((Nat.irreducible_iff_nat_prime 7).mpr (by decide : Nat.Prime 7)).squarefree)

example : (weightedConsecutiveDefiningSet 225 (squareSet 225)).Nonempty ∧
    weightedConsecutiveConstant 225 (squareSet 225) = 9 := by
  exact weightedConsecutiveConstant_squareSet_square_oddSquarefree 225 15
    (by decide) (by decide) (by decide) squarefree_fifteen

example (S : Fin 9 → ZMod 225) : HasConsecutiveWeightedZeroSumSubseq (squareSet 225) S := by
  have h := (weightedConsecutiveConstant_squareSet_square_oddSquarefree 225 15
    (by decide) (by decide) (by decide) squarefree_fifteen).2
  exact (mem_weightedConsecutiveDefiningSet.mp
    ((weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mp h).1).2 S

example : ∃ S : Fin 8 → ZMod 225, ¬ HasConsecutiveWeightedZeroSumSubseq (squareSet 225) S := by
  by_contra! h
  have h8 : 8 ∈ weightedConsecutiveDefiningSet 225 (squareSet 225) :=
    mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, h⟩
  have hle := Nat.sInf_le h8
  change weightedConsecutiveConstant 225 (squareSet 225) ≤ 8 at hle
  rw [(weightedConsecutiveConstant_squareSet_square_oddSquarefree 225 15
    (by decide) (by decide) (by decide) squarefree_fifteen).2] at hle
  omega

end MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetSquareOddSquarefree
