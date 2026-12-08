/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountEightDissectionModFour

/-!
# Nonzero instances of the eight-dissection

The two congruences give `PD₂(8) ≡ 2` and `PD₂(52) ≡ 2` modulo four.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Corollary 3.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountEightDissectionModFour

private lemma coeff_one_f1 : coeff 1 (qEulerProduct 1) = -1 := by
  rw [qEulerProduct_one, show 1 = pentagonal 1 by norm_num [pentagonal_def],
    coeff_pentagonalSeries_pentagonal]
  simp

/-- The first congruence at `n = 1` gives a nonzero residue. -/
public theorem counts_eight_mod_four : oddDesignatedSummandsCount 8 ≡ 2 [ZMOD 4] := by
  have h := (oddDesignatedSummandsCount_eight_dissection_mod_four 1).1
  have hf3 : coeff 1 (qEulerProduct 3 ^ 2) = 0 := by
    rw [qEulerProduct_eq_expand 3 (by decide), ← map_pow]
    exact coeff_expand_of_not_dvd _ _ _ (by omega)
  have hf1 : coeff 1 (qEulerProduct 1 ^ 6) = -6 := by
    norm_num [coeff_one_pow,
      coeff_one_f1, constantCoeff_qEulerProduct (by decide : 1 ≤ 1)]
  have hc : coeff 1 (qEulerProduct 3 ^ 2 *
      PowerSeries.mk (fun k => oddDesignatedSummandsCount (8 * k))) =
      oddDesignatedSummandsCount 8 := by
    simp [coeff_one_mul, hf3,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 3)]
  rw [hc, hf1] at h
  exact h.trans (by decide : (-6 : ℤ) ≡ 2 [ZMOD 4])

/-- The second congruence at `n = 6` gives a nonzero residue. -/
public theorem counts_fifty_two_mod_four : oddDesignatedSummandsCount 52 ≡ 2 [ZMOD 4] := by
  have h := (oddDesignatedSummandsCount_eight_dissection_mod_four 6).2
  have hc : coeff 6 (qEulerProduct 6 ^ 2) = -2 := by
    rw [qEulerProduct_eq_expand 6 (by decide), ← map_pow]
    change coeff (6 * 1) (expand 6 (by decide) (pentagonalSeries ℤ ^ 2)) = -2
    rw [coeff_expand_mul, ← qEulerProduct_one, pow_two, coeff_one_mul]
    norm_num [coeff_one_f1, coeff_zero_eq_constantCoeff,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 1)]
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at h
  rw [hc] at h
  exact h.trans (by decide : (-2 : ℤ) ≡ 2 [ZMOD 4])

end OddDesignatedSummandsOddDesignatedSummandsCountEightDissectionModFour
end MathlibExtTest.Combinatorics.Enumerative.Partition
