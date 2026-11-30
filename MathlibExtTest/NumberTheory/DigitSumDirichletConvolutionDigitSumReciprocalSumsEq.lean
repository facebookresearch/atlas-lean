/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DigitSumDirichletConvolutionDigitSumReciprocalSumsEq
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.DigitSumPartialSum
import MathlibExt.NumberTheory.Digits.TrollopeDelange
import MathlibExt.NumberTheory.DigitSumDirichletConvolutionDigitSumAuxiliaryIsBigO
import MathlibExt.NumberTheory.Digits.DigitSumArithSqPartialSum
import MathlibExt.NumberTheory.Digits.DigitSumArithPowPartialSum

/-! # Tests for `MathlibExt.NumberTheory.DigitSumDirichletConvolutionDigitSumReciprocalSumsEq` -/

namespace MathlibExtTest.NumberTheory.DigitSumDirichletConvolutionDigitSumReciprocalSumsEq

open MetaMathlibExt Real

-- The first reciprocal sum at `q = 2`, `x = 2` is `1 + 1 / 2`.
example : (((2 : ℕ) : ℝ) - 1) * log 2 ^ 2 / (4 * log (↑(2 : ℕ))) +
    (((2 : ℕ) : ℝ) - 1) * log 2 / (2 * log (↑(2 : ℕ))) +
    trollopeDelangeFluctuation 2 (log 2 / log (↑(2 : ℕ))) + digitSumFluctuationIntegral 2 2 +
    digitSumRemainder 2 2 / 2 + digitSumRemainderIntegral 2 2 = 3 / 2 := by
  rw [← (digitSum_reciprocal_sums_eq 2 (by decide) 2 (by norm_num)).1,
    show ⌊(2 : ℝ)⌋₊ = 2 from (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [show (Nat.digits 2 1).sum = 1 from by decide,
    show (Nat.digits 2 2).sum = 1 from by decide]

-- The second reciprocal sum at `q = 2`, `x = 2` is `log 2 / 2`.
example : (((2 : ℕ) : ℝ) - 1) * log 2 ^ 3 / (6 * log (↑(2 : ℕ))) +
    (((2 : ℕ) : ℝ) - 1) * log 2 ^ 2 / (4 * log (↑(2 : ℕ))) +
    log 2 * trollopeDelangeFluctuation 2 (log 2 / log (↑(2 : ℕ))) +
    (log 2 - 1) * digitSumFluctuationIntegral 2 2 - digitSumFluctuationDoubleIntegral 2 2 +
    digitSumRemainder 2 2 * log 2 / 2 + (log 2 - 1) * digitSumRemainderIntegral 2 2 -
    digitSumRemainderDoubleIntegral 2 2 = log 2 / 2 := by
  rw [← (digitSum_reciprocal_sums_eq 2 (by decide) 2 (by norm_num)).2,
    show ⌊(2 : ℝ)⌋₊ = 2 from (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [show (Nat.digits 2 1).sum = 1 from by decide,
    show (Nat.digits 2 2).sum = 1 from by decide, Real.log_one]

-- The first reciprocal sum at `q = 3`, `x = 5 / 2` is `1 + 1`.
example : (((3 : ℕ) : ℝ) - 1) * log (5 / 2) ^ 2 / (4 * log (↑(3 : ℕ))) +
    (((3 : ℕ) : ℝ) - 1) * log (5 / 2) / (2 * log (↑(3 : ℕ))) +
    trollopeDelangeFluctuation 3 (log (5 / 2) / log (↑(3 : ℕ))) +
    digitSumFluctuationIntegral 3 (5 / 2) + digitSumRemainder 3 (5 / 2) / (5 / 2) +
    digitSumRemainderIntegral 3 (5 / 2) = 2 := by
  rw [← (digitSum_reciprocal_sums_eq 3 (by decide) (5 / 2) (by norm_num)).1,
    show ⌊(5 / 2 : ℝ)⌋₊ = 2 from
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [show (Nat.digits 3 1).sum = 1 from by decide,
    show (Nat.digits 3 2).sum = 2 from by decide]

end MathlibExtTest.NumberTheory.DigitSumDirichletConvolutionDigitSumReciprocalSumsEq
