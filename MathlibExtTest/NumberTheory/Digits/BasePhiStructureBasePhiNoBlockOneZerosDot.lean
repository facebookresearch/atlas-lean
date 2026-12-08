/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNoBlockOneZerosDot

/-!
# Tests for `basePhi_no_block_one_zeros_dot`

Each forbidden block is placed in a Bergman expansion, so the theorem shows that its value is not
a natural number. The last tests show that the hypothesis `1 ≤ m` and the digit `d_{-1}` matter:
for `m = 0` the block `10 · 0` occurs in the expansion `10.01` of `2`, and the block `100 · 0`
occurs in the expansion `100.01` of `3`.
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNoBlockOneZerosDot

open MetaMathlibExt

-- First block, `m = 1`: the expansion `100.1` has the digits `100 · 1`, so it is not the base
-- phi expansion of any natural number.
example (N : ℕ) : basePhiValue {2, -1} ≠ N := by
  intro h
  have hS : IsBasePhiExpansion N {2, -1} := ⟨by unfold IsBergmanExpansion; decide, h⟩
  exact (basePhi_no_block_one_zeros_dot 1 le_rfl N _ hS).1 (by simp [HasDigitBlock])

-- First block, `m = 2`: the expansion `10000.1` has the digits `10000 · 1`.
example (N : ℕ) : basePhiValue {4, -1} ≠ N := by
  intro h
  have hS : IsBasePhiExpansion N {4, -1} := ⟨by unfold IsBergmanExpansion; decide, h⟩
  exact (basePhi_no_block_one_zeros_dot 2 (by norm_num) N _ hS).1 (by simp [HasDigitBlock])

-- Second block, `m = 1`: the expansion `1000.01` has the digits `1000 · 0`.
example (N : ℕ) : basePhiValue {3, -2} ≠ N := by
  intro h
  have hS : IsBasePhiExpansion N {3, -2} := ⟨by unfold IsBergmanExpansion; decide, h⟩
  exact (basePhi_no_block_one_zeros_dot 1 le_rfl N _ hS).2 (by simp [HasDigitBlock])

-- Second block, `m = 2`: the expansion `100000` has the digits `100000 · 0`.
example (N : ℕ) : basePhiValue {5} ≠ N := by
  intro h
  have hS : IsBasePhiExpansion N {5} := ⟨by unfold IsBergmanExpansion; decide, h⟩
  exact (basePhi_no_block_one_zeros_dot 2 (by norm_num) N _ hS).2 (by simp [HasDigitBlock])

-- The hypothesis `1 ≤ m` is needed: for `m = 0` the second block `10 · 0` occurs in `10.01`,
-- the base phi expansion of `2`.
example : IsBasePhiExpansion 2 {1, -2} ∧
    HasDigitBlock {1, -2} (2 * (0 : ℕ) + 1) (1 :: List.replicate (2 * 0 + 1) 0 ++ [0]) :=
  ⟨⟨isBergmanExpansion_one_neg_two, by rw [basePhiValue_one_neg_two]; norm_num⟩,
    by simp [HasDigitBlock]⟩

-- The digit `d_{-1}` matters: `100 · 0` occurs in `100.01`, the base phi expansion of `3`,
-- while `100 · 1` never occurs.
example : IsBasePhiExpansion 3 {2, -2} ∧ HasDigitBlock {2, -2} 2 [1, 0, 0, 0] := by
  refine ⟨⟨by unfold IsBergmanExpansion; decide, ?_⟩, by simp [HasDigitBlock]⟩
  rw [basePhiValue, Finset.sum_pair (by decide), zpow_neg, zpow_ofNat, ← inv_pow,
    Real.inv_goldenRatio, neg_sq, Real.goldenRatio_sq, Real.goldenConj_sq]
  push_cast
  linarith [Real.goldenRatio_add_goldenConj]

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNoBlockOneZerosDot
