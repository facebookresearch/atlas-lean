/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectPrimeReciprocalSumLtLogTwoSub
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for Zelinsky's upper bound on the prime reciprocal sum of an odd perfect number

Since no odd perfect number is known, the bound is exercised through corollaries:
dropping the positive correction term gives a strict `log 2` bound, and combining
with the numeric estimate `log 2 < 0.6931471808` gives a concrete constant bound.
-/

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectPrimeReciprocalSumLtLogTwoSub

open MetaMathlibExt

-- The correction term is positive, so the bound implies the sum is below `log 2`.
example (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) (h11 : 11 ≤ n.minFac) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p < Real.log 2 := by
  have h := oddPerfect_primeReciprocalSum_lt_log_two_sub n hodd hperf h11
  have hpos : (0 : ℝ) < 11 / (50 * (n.minFac : ℝ) ^ 2) := by
    have hmf : (0 : ℝ) < n.minFac := by
      have h0 : 0 < n.minFac := lt_of_lt_of_le (by norm_num) h11
      exact_mod_cast h0
    positivity
  linarith

-- With `log 2 < 0.6931471808`, the prime reciprocal sum is below that constant.
example (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) (h11 : 11 ≤ n.minFac) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p < 0.6931471808 := by
  have h := oddPerfect_primeReciprocalSum_lt_log_two_sub n hodd hperf h11
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < 11 / (50 * (n.minFac : ℝ) ^ 2) := by
    have hmf : (0 : ℝ) < n.minFac := by
      have h0 : 0 < n.minFac := lt_of_lt_of_le (by norm_num) h11
      exact_mod_cast h0
    positivity
  linarith

end MathlibExtTest.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectPrimeReciprocalSumLtLogTwoSub
