/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.PrimitiveNondeficientExistsPowFactorizationAddOneLtTwoMulRadical

/-!
# Tests for the small-component bound with three or four prime factors

The examples exercise the three-prime and four-prime cases at 945 and 3465.

Statements from Joshua Zelinsky, "Must a Primitive Non-Deficient
Number Always Have a Small Component?", *Journal of Integer
Sequences* 29 (2026), Article 26.4.3
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.tex>).
-/

namespace MathlibExtTest.NumberTheory.PrimitiveNondeficientExistsPowFactorizationAddOneLtTwoMulRadical

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

/-- At 945, an odd primitive non-deficient number with three prime factors, some prime factor
p with exponent a satisfies p^(a+1) < 210, twice the radical. -/
theorem exists_pow_lt_945 :
    ∃ p ∈ (945 : ℕ).primeFactors, p ^ ((945 : ℕ).factorization p + 1) < 210 := by
  have hn : IsPrimitiveNondeficient 945 := by
    unfold IsPrimitiveNondeficient IsNondeficient
    decide +kernel
  have hk : (945 : ℕ).primeFactors.card = 3 := by decide +kernel
  have hR : ∏ q ∈ (945 : ℕ).primeFactors, q = 105 := by decide +kernel
  obtain ⟨p, hp, hlt⟩ := exists_pow_factorization_add_one_lt_two_mul_radical 945
    (by decide) hn (Or.inl hk)
  rw [hR] at hlt
  norm_num at hlt
  exact ⟨p, hp, hlt⟩

/-- At 3465, an odd primitive non-deficient number with four prime factors, some prime factor
p with exponent a satisfies p^(a+1) < 2310, twice the radical. -/
theorem exists_pow_lt_3465 :
    ∃ p ∈ (3465 : ℕ).primeFactors, p ^ ((3465 : ℕ).factorization p + 1) < 2310 := by
  have hn : IsPrimitiveNondeficient 3465 := by
    unfold IsPrimitiveNondeficient IsNondeficient
    decide +kernel
  have hk : (3465 : ℕ).primeFactors.card = 4 := by decide +kernel
  have hR : ∏ q ∈ (3465 : ℕ).primeFactors, q = 1155 := by decide +kernel
  obtain ⟨p, hp, hlt⟩ := exists_pow_factorization_add_one_lt_two_mul_radical 3465
    (by decide) hn (Or.inr hk)
  rw [hR] at hlt
  norm_num at hlt
  exact ⟨p, hp, hlt⟩

/-- The prime 3 realizes the bound at 945. -/
example : (3 : ℕ) ∈ (945 : ℕ).primeFactors
    ∧ (3 : ℕ) ^ ((945 : ℕ).factorization 3 + 1) < 210 := by
  constructor
  · decide +kernel
  · have hfact : (945 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hfact]
    norm_num

/-- The prime 3 realizes the bound at 3465. -/
example : (3 : ℕ) ∈ (3465 : ℕ).primeFactors
    ∧ (3 : ℕ) ^ ((3465 : ℕ).factorization 3 + 1) < 2310 := by
  constructor
  · decide +kernel
  · have hfact : (3465 : ℕ).factorization 3 = 2 := by decide +kernel
    rw [hfact]
    norm_num

end MathlibExtTest.NumberTheory.PrimitiveNondeficientExistsPowFactorizationAddOneLtTwoMulRadical
