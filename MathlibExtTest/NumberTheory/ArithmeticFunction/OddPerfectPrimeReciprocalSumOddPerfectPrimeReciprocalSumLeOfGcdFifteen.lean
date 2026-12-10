/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectPrimeReciprocalSumLeOfGcdFifteen
import Mathlib.Tactic.Linarith

/-!
# Corollaries of the odd-perfect prime reciprocal bounds

These tests obtain strict rational bounds from each gcd branch, using coprimality
or divisibility hypotheses on an odd perfect number.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59
(arXiv:2402.14234v5), Proposition 1, Table 1.
-/

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectPrimeReciprocalSumLeOfGcdFifteen

example (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) (hcop : Nat.Coprime 15 n) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p < 7 / 10 := by
  have h := (MetaMathlibExt.oddPerfect_primeReciprocalSum_le_of_gcd_fifteen n hodd hperf).1
    hcop.gcd_eq_one
  linarith

example (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) (h3 : 3 ∣ n) (h5 : ¬5 ∣ n) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p < 2 / 3 := by
  have hcop : Nat.Coprime 5 n := ((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr h5
  have hgcd : Nat.gcd 15 n = 3 := by
    simpa using Nat.gcd_mul_of_coprime_of_dvd hcop h3
  have h := (MetaMathlibExt.oddPerfect_primeReciprocalSum_le_of_gcd_fifteen n hodd hperf).2.1
    hgcd
  linarith

example (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) (h5 : 5 ∣ n) (h3 : ¬3 ∣ n) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p < 17 / 25 := by
  have hcop : Nat.Coprime 3 n := ((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr h3
  have hgcd : Nat.gcd 15 n = 5 := by
    simpa using Nat.gcd_mul_of_coprime_of_dvd hcop h5
  have h := (MetaMathlibExt.oddPerfect_primeReciprocalSum_le_of_gcd_fifteen n hodd hperf).2.2.1
    hgcd
  linarith

example (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) (h15 : 15 ∣ n) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p < 27 / 40 := by
  have h := (MetaMathlibExt.oddPerfect_primeReciprocalSum_le_of_gcd_fifteen n hodd hperf).2.2.2
    (Nat.gcd_eq_left h15)
  linarith

end MathlibExtTest.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectPrimeReciprocalSumLeOfGcdFifteen
