/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Numerical.RationalPrefixRecovery
import Mathlib.Tactic.NormNum

/-! Exact cell boundaries and binary prefix values for small denominator bounds. -/

open Cslib.Numerical.RationalPrefix

private theorem scale_one : dyadicScale 1 = 1 := by
  rw [dyadicScale_eq, prefixBitCount_eq]
  change (2 : ℕ) ^ Nat.clog 2 (2 ^ 0) = 1
  rw [Nat.clog_pow 2 0 (by decide)]
  norm_num

private theorem scale_two : dyadicScale 2 = 4 := by
  rw [dyadicScale_eq, prefixBitCount_eq, Nat.clog_pow 2 2 (by decide)]
  norm_num

private theorem scale_four : dyadicScale 4 = 16 := by
  rw [dyadicScale_eq, prefixBitCount_eq]
  change (2 : ℕ) ^ Nat.clog 2 (2 ^ 4) = 16
  rw [Nat.clog_pow 2 4 (by decide)]
  norm_num

/-- The bound one needs zero prefix bits; the valid pair `(0,1)` lies in that cell. -/
example : prefixBitCount 1 = 0 ∧ ReducedWithin 1 0 1 ∧ (0 : ℚ) ∈ prefixCell 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [prefixBitCount_eq]
    exact Nat.clog_of_right_le_one (by decide) 2
  · rw [reducedWithin_iff]; decide
  · rw [mem_prefixCell, scale_one]; norm_num

/-- A denominator equal to the bound remains admissible at a dyadic left endpoint. -/
example : ReducedWithin 4 3 4 ∧ (3 / 4 : ℚ) ∈ prefixCell 4 12 ∧
    prefixValue 4 3 4 = 12 ∧ prefixMidpoint 4 12 = 25 / 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reducedWithin_iff]; decide
  · apply (mem_prefixCell_iff_prefixValue 4 12 (by decide : 0 < (4 : ℕ))).mpr
    rw [prefixValue_eq, scale_four]
  · rw [prefixValue_eq, scale_four]
  · rw [prefixMidpoint_eq, scale_four]; norm_num

/-- Adjacent cells do not share the fraction at their common endpoint. -/
example : (1 / 2 : ℚ) ∉ prefixCell 2 1 ∧ (1 / 2 : ℚ) ∈ prefixCell 2 2 := by
  rw [mem_prefixCell, mem_prefixCell, scale_two]
  norm_num
