/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddPartFactorialTwoAdicExistsTwoAdicOddDoubleFactorialLimit
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NormNum

/-!
# Tests for the 2-adic limits of normalized odd double factorials and odd factorial parts
-/

namespace MathlibExtTest.NumberTheory.OddPartFactorialTwoAdicExistsTwoAdicOddDoubleFactorialLimit

open MetaMathlibExt

-- At `e = 3` the normalized quotient is `(105 - 1) / 8 = 13`.
private theorem normalized_quotient_three :
    ((oddDoubleFactorial 3 : ℤ) - 1) / (2 : ℤ) ^ 3 = 13 := by
  have h : oddDoubleFactorial 3 = 105 := by
    rw [oddDoubleFactorial_eq, oddRangeProduct_eq]
    decide +kernel
  norm_num [h]

-- At `e = 4` the quotient is `(2027025 - 1) / 16 = 126689`.
private theorem normalized_quotient_four :
    ((oddDoubleFactorial 4 : ℤ) - 1) / (2 : ℤ) ^ 4 = 126689 := by
  have h : oddDoubleFactorial 4 = 2027025 := by
    rw [oddDoubleFactorial_eq, oddRangeProduct_eq]
    decide +kernel
  norm_num [h]

example (w : ℤ_[2])
    (hw : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ (e - 1) ∣ w -
        (↑(((oddDoubleFactorial e : ℤ) - 1) / (2 : ℤ) ^ e) : ℤ_[2])) :
    (2 : ℤ_[2]) ^ 2 ∣ w - 13 := by
  have h3 := hw 3 (by norm_num)
  rw [normalized_quotient_three] at h3
  simpa using h3

-- The quotient at `e = 4` is `1` modulo `8`, so `w ≡ 1 mod 8`.
private theorem normalized_limit_mod_eight (w : ℤ_[2])
    (hw : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ (e - 1) ∣ w -
        (↑(((oddDoubleFactorial e : ℤ) - 1) / (2 : ℤ) ^ e) : ℤ_[2])) :
    (2 : ℤ_[2]) ^ 3 ∣ w - 1 := by
  have h4 := hw 4 (by norm_num)
  rw [normalized_quotient_four] at h4
  have hmod : (2 : ℤ_[2]) ^ 3 ∣ ((126689 : ℤ) : ℤ_[2]) - 1 := by
    have h := (PadicInt.pow_p_dvd_int_iff (p := 2) 3 (126689 - 1)).mpr (by norm_num)
    simpa only [Nat.cast_ofNat, Int.cast_sub, Int.cast_one] using h
  rw [← sub_add_sub_cancel w ((126689 : ℤ) : ℤ_[2]) 1]
  exact dvd_add h4 hmod

-- The witness from the theorem satisfies the defining property and both values above.
example : ∃ w : ℤ_[2],
    (∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ (e - 1) ∣ w -
        (↑(((oddDoubleFactorial e : ℤ) - 1) / (2 : ℤ) ^ e) : ℤ_[2])) ∧
    (2 : ℤ_[2]) ^ 2 ∣ w - 13 ∧ (2 : ℤ_[2]) ^ 3 ∣ w - 1 := by
  obtain ⟨w, hw⟩ := exists_twoAdic_oddDoubleFactorial_limit
  refine ⟨w, hw, ?_, normalized_limit_mod_eight w hw⟩
  have h3 := hw 3 (by norm_num)
  rw [normalized_quotient_three] at h3
  simpa using h3

private theorem odd_part_factorial_of_digit_sum_one {n : ℕ} (hn : (Nat.digits 2 n).sum = 1) :
    oddPart n.factorial = n.factorial / 2 ^ (n - 1) := by
  have h : n.factorial.factorization 2 = n - 1 := by
    simpa [hn] using Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  rw [oddPart_eq, h]

private theorem odd_part_factorial_four : oddPart (Nat.factorial 4) = 3 := by
  rw [odd_part_factorial_of_digit_sum_one (by decide)]
  decide

private theorem odd_part_factorial_eight : oddPart (Nat.factorial 8) = 315 := by
  rw [odd_part_factorial_of_digit_sum_one (by decide)]
  decide

-- The first two congruences have the explicit common representative 11: 3 + 8 = 11,
-- and 315 - 19 * 16 = 11. Neither limit theorem is needed for these checks.
example : (2 : ℤ_[2]) ^ 3 ∣ (11 : ℤ_[2]) - (oddPart (Nat.factorial 4) : ℤ_[2]) := by
  rw [odd_part_factorial_four]
  refine ⟨1, by norm_num⟩

example : (2 : ℤ_[2]) ^ 4 ∣ (11 : ℤ_[2]) - (oddPart (Nat.factorial 8) : ℤ_[2]) := by
  rw [odd_part_factorial_eight]
  refine ⟨-19, by norm_num⟩

-- Specialize the limit witness to its residue modulo 8.
example : ∃ z : ℤ_[2], (2 : ℤ_[2]) ^ 3 ∣ z - 3 := by
  obtain ⟨z, hz⟩ := exists_twoAdic_oddPart_factorial_limit
  exact ⟨z, by simpa [odd_part_factorial_four] using hz 3 (by norm_num)⟩

end MathlibExtTest.NumberTheory.OddPartFactorialTwoAdicExistsTwoAdicOddDoubleFactorialLimit
