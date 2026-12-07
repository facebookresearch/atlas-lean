/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedConsecutiveOddTwoPower
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for consecutive square-weighted zero sums modulo odd powers of two -/

open MetaMathlibExt

private theorem four_mem_squareSet_eight : (4 : ZMod 8) ∈ squareSet 8 :=
  mem_squareSet_iff.mpr ⟨by decide, 2, by decide⟩

-- A nonzero even first term: 4 * 2 = 0 modulo 8.
example : HasConsecutiveWeightedZeroSumSubseq (squareSet 8) (![2, 1] : Fin 2 → ZMod 8) := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨0, 0, le_rfl, fun _ => 4, fun _ _ => four_mem_squareSet_eight, ?_⟩
  rw [Finset.Icc_self, Finset.sum_singleton]
  decide

-- A nonzero even second term: 4 * 6 = 0 modulo 8.
example : HasConsecutiveWeightedZeroSumSubseq (squareSet 8) (![1, 6] : Fin 2 → ZMod 8) := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨1, 1, le_rfl, fun _ => 4, fun _ _ => four_mem_squareSet_eight, ?_⟩
  rw [Finset.Icc_self, Finset.sum_singleton]
  decide

-- Two odd terms: 4 * 1 + 4 * 3 = 0 modulo 8.
example : HasConsecutiveWeightedZeroSumSubseq (squareSet 8) (![1, 3] : Fin 2 → ZMod 8) := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨0, 1, by decide, fun _ => 4, fun _ _ => four_mem_squareSet_eight, ?_⟩
  rw [show Finset.Icc (0 : Fin 2) 1 = Finset.univ from by decide, Fin.sum_univ_two]
  decide

-- Public API at the smallest odd exponent.
example : weightedConsecutiveConstant 2 (squareSet 2) ≤ 2 :=
  weightedConsecutiveConstant_squareSet_odd_twoPower_le_two 1 (by decide)
