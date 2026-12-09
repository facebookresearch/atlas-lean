/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissection
import Mathlib.Tactic.NormNum

/-!
# Tests for the 4-dissection of odd designated-summand partition counts

The coefficient of `X` in each dissection gives the counts at `4`, `5`, `6` and `7`.
The residue-zero test also uses the shifted summand on the right-hand side.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 4.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition

namespace OddDesignatedSummandsOddDesignatedSummandsCountFourDissection

private lemma pentagonal_constant : constantCoeff (pentagonalSeries ℤ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  convert (coeff_pentagonalSeries_pentagonal (R := ℤ) 0) using 1 <;> norm_num [pentagonal_def]

example : oddDesignatedSummandsCount 4 = 5 := by
  have h := congrArg (coeff 1) oddDesignatedSummandsCount_four_dissection.1
  norm_num [coeff_one_mul, coeff_one_pow, pentagonal_constant,
    qEulerProduct_eq_expand, coeff_expand, coeff_pentagonalSeries_one,
    oddDesignatedSummandsCount_zero] at h
  omega

example : oddDesignatedSummandsCount 5 = 8 := by
  have h := congrArg (coeff 1) oddDesignatedSummandsCount_four_dissection.2.1
  norm_num [coeff_one_mul, coeff_one_pow, pentagonal_constant,
    qEulerProduct_eq_expand, coeff_expand, coeff_pentagonalSeries_one,
    oddDesignatedSummandsCount_one] at h
  omega

example : oddDesignatedSummandsCount 6 = 12 := by
  have h := congrArg (coeff 1) oddDesignatedSummandsCount_four_dissection.2.2.1
  norm_num [coeff_one_mul, coeff_one_pow, pentagonal_constant,
    qEulerProduct_eq_expand, coeff_expand, coeff_pentagonalSeries_one,
    oddDesignatedSummandsCount_two] at h
  omega

example : oddDesignatedSummandsCount 7 = 16 := by
  have h := congrArg (coeff 1) oddDesignatedSummandsCount_four_dissection.2.2.2
  norm_num [coeff_one_mul, coeff_one_pow, pentagonal_constant,
    qEulerProduct_eq_expand, coeff_expand, coeff_pentagonalSeries_one,
    oddDesignatedSummandsCount_three] at h
  omega

end OddDesignatedSummandsOddDesignatedSummandsCountFourDissection

end MathlibExtTest.Combinatorics.Enumerative.Partition
