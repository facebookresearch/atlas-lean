/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountTwoDissectionModFour

/-!
# Tests for the 2-dissection of odd designated-summand partition counts modulo four

The even congruence at degree four and the odd congruence at degree six both have residue two.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 5.
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountTwoDissectionModFour

example :
    coeff 4 (qEulerProduct 1 ^ 2 * qEulerProduct 3 ^ 2 *
      PowerSeries.mk (fun k => oddDesignatedSummandsCount (2 * k))) ≡ 2 [ZMOD 4] := by
  have hc : coeff 4 (qEulerProduct 4 ^ 2) = -2 := by
    rw [← expand_qEulerProduct 4 1 (by decide) one_ne_zero, ← map_pow]
    change coeff (4 * 1) (expand 4 (by decide) (qEulerProduct 1 ^ 2)) = -2
    rw [coeff_expand_mul, coeff_one_pow, constantCoeff_qEulerProduct (by decide),
      qEulerProduct_one, coeff_pentagonalSeries_one]
    decide
  have h := (oddDesignatedSummandsCount_two_dissection_mod_four 4).1
  rw [hc] at h
  exact h.trans (by decide)

example : oddDesignatedSummandsCount 13 ≡ 2 [ZMOD 4] := by
  have hc : coeff 6 (qEulerProduct 6 ^ 2) = -2 := by
    rw [← expand_qEulerProduct 6 1 (by decide) one_ne_zero, ← map_pow]
    change coeff (6 * 1) (expand 6 (by decide) (qEulerProduct 1 ^ 2)) = -2
    rw [coeff_expand_mul, coeff_one_pow, constantCoeff_qEulerProduct (by decide),
      qEulerProduct_one, coeff_pentagonalSeries_one]
    decide
  have h := (oddDesignatedSummandsCount_two_dissection_mod_four 6).2
  rw [hc] at h
  exact h.trans (by decide)

end OddDesignatedSummandsOddDesignatedSummandsCountTwoDissectionModFour
end MathlibExtTest.Combinatorics.Enumerative.Partition
