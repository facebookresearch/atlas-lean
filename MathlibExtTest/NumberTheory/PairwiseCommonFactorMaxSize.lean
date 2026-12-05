/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairwiseCommonFactorMaxSize

/-! Regression tests for Erdős Problem 534. -/

open MathlibExt.NumberTheory.PairwiseCommonFactorSetErdosProblem534Wanted

private theorem comparator_two : ahlswedeKhachatrianSet 2 2 = {2} := by
  unfold ahlswedeKhachatrianSet
  rw [Nat.prime_two.primeFactors]
  decide +kernel

example (A : Finset ℕ) (hA : IsPairwiseNonCoprimeWithTop 2 A) : A.card ≤ 1 := by
  obtain ⟨q, hq, h⟩ := pairwiseCommonFactorMaxSize_holds 2 (by decide)
  have hp : q = 2 := by simpa [Nat.prime_two.primeFactors] using hq
  subst q
  simpa [comparator_two] using h A hA

private theorem primeFactors_twenty_seven : (27 : ℕ).primeFactors = {3} := by
  rw [show (27 : ℕ) = 3 ^ 3 by decide,
    Nat.primeFactors_prime_pow (by decide : (3 : ℕ) ≠ 0) (by decide : Nat.Prime 3)]

private theorem comparator_twenty_seven : (ahlswedeKhachatrianSet 27 3).card = 9 := by
  unfold ahlswedeKhachatrianSet
  rw [primeFactors_twenty_seven]
  decide +kernel

example (A : Finset ℕ) (hA : IsPairwiseNonCoprimeWithTop 27 A) : A.card ≤ 9 := by
  obtain ⟨q, hq, h⟩ := pairwiseCommonFactorMaxSize_holds 27 (by decide)
  have hp : q = 3 := by simpa [primeFactors_twenty_seven] using hq
  subst q
  simpa [comparator_twenty_seven] using h A hA

private theorem primeFactors_one_hundred_five : (105 : ℕ).primeFactors = {3, 5, 7} := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  rw [show (105 : ℕ) = (3 * 5) * 7 by decide,
    Nat.primeFactors_mul (by decide : 3 * 5 ≠ 0) h7.ne_zero,
    Nat.primeFactors_mul h3.ne_zero h5.ne_zero,
    h3.primeFactors, h5.primeFactors, h7.primeFactors]
  decide

-- With three distinct odd primes, the longest prefix is smaller than the singleton prefix.
example : (ahlswedeKhachatrianSet 105 3).card = 35 := by
  unfold ahlswedeKhachatrianSet
  rw [primeFactors_one_hundred_five]
  decide +kernel

example : (ahlswedeKhachatrianSet 105 7).card = 29 := by
  unfold ahlswedeKhachatrianSet
  rw [primeFactors_one_hundred_five]
  decide +kernel

example : 105 ∈ ahlswedeKhachatrianSet 105 7 := by
  unfold ahlswedeKhachatrianSet
  rw [primeFactors_one_hundred_five]
  decide +kernel

example : 14 ∈ ahlswedeKhachatrianSet 105 7 := by
  unfold ahlswedeKhachatrianSet
  rw [primeFactors_one_hundred_five]
  decide +kernel

example : 77 ∉ ahlswedeKhachatrianSet 105 7 := by
  unfold ahlswedeKhachatrianSet
  rw [primeFactors_one_hundred_five]
  decide +kernel
