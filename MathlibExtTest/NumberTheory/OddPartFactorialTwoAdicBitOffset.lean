/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import MathlibExt.NumberTheory.OddPartFactorialTwoAdicBitOffset

open MetaMathlibExt
open scoped Nat

-- The first admissible exponent has no odd blocks.
example : oddPart (Nat.factorial (2 ^ 1)) = 1 := by
  rw [oddPart_factorial_eq_prod_h 1 (by decide)]
  decide

-- The first nonempty product has only the factor three.
example : oddPart (Nat.factorial (2 ^ 2)) = 3 := by
  rw [oddPart_factorial_eq_prod_h 2 (by decide)]
  decide

-- The previous block now occurs twice, giving 3^2 * (5 * 7).
example : oddPart (Nat.factorial (2 ^ 3)) = 315 := by
  rw [oddPart_factorial_eq_prod_h 3 (by decide)]
  decide

private theorem factorization_eight_factorial : (8 !).factorization 2 = 7 := by
  rw [Nat.factorization_factorial (b := 4) Nat.prime_two (by decide)]
  norm_num [Finset.sum_Ico_succ_top]

private theorem factorization_four_factorial : (4 !).factorization 2 = 3 := by
  rw [Nat.factorization_factorial (b := 3) Nat.prime_two (by decide)]
  norm_num [Finset.sum_Ico_succ_top]

-- At the smallest positive width and eligible exponent, the offset sends 0 to 1.
example : (unstableBits 2 1 : ZMod 2) + 1 = (stableBits 3 1 : ZMod 2) := by
  rw [unstableBits_eq, stableBits_eq, show (2 : ℕ) ^ 2 = 4 by decide,
    show (2 : ℕ) ^ (3 + 1 - 1) = 8 by decide, oddPart_eq, oddPart_eq,
    factorization_four_factorial, factorization_eight_factorial]
  decide

-- Table 1 has unstable block 11 at e = 3 and stable block 00 at the same positions
-- in the row e = 5. Compute both blocks independently and check the offset modulo 4.
example : (unstableBits 3 2 : ZMod 4) + 1 = (stableBits 4 2 : ZMod 4) := by
  have h₃₂ : (32 !).factorization 2 = 31 := by
    rw [Nat.factorization_factorial (b := 6) Nat.prime_two (by decide)]
    norm_num [Finset.sum_Ico_succ_top]
  rw [unstableBits_eq, stableBits_eq, show (2 : ℕ) ^ 3 = 8 by decide,
    show (2 : ℕ) ^ (4 + 2 - 1) = 32 by decide, oddPart_eq, oddPart_eq,
    factorization_eight_factorial, h₃₂]
  decide

-- The public theorem applies at the boundary d = e - 1.
example : ∃ K : ℤ_[2], (2 : ℤ_[2]) ^ 2 ∣ (unstableBits 3 2 : ℤ_[2]) + K -
    (stableBits 4 2 : ℤ_[2]) := by
  obtain ⟨K, hK⟩ := exists_twoAdic_unstable_add_eq_stable
  exact ⟨K, hK 2 3 (by decide)⟩

private theorem oddPart_four_factorial : oddPart (4 !) = 3 := by
  rw [oddPart_eq, factorization_four_factorial]
  decide

private theorem normalized_difference_at_three :
    ((oddPart (8 !) : ℤ) - (oddPart (4 !) : ℤ)) / 8 = 39 := by
  have h₈ : oddPart (8 !) = 315 := by
    rw [oddPart_eq, factorization_eight_factorial]
    decide
  rw [h₈, oddPart_four_factorial]
  decide

private theorem oddDoubleFactorial_three : oddDoubleFactorial 3 = 105 := by
  rw [oddDoubleFactorial_eq, oddRangeProduct_eq]
  decide

-- At e = 3 the normalized difference is 39; the product of the two factors 3 and 13
-- has the same residue modulo 4.
example :
    (↑(((oddPart (8 !) : ℤ) - (oddPart (4 !) : ℤ)) / 8) : ZMod 4) = 3 ∧
      (oddPart (4 !) : ZMod 4) * (↑(((oddDoubleFactorial 3 : ℤ) - 1) / 8) : ZMod 4) = 3 := by
  rw [normalized_difference_at_three, oddPart_four_factorial, oddDoubleFactorial_three]
  decide

-- The public theorem, with an actual odd-double-factorial limit, gives the e = 3 congruence.
example (z : ℤ_[2])
    (hz : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ e ∣ z - (oddPart (Nat.factorial (2 ^ (e - 1))) : ℤ_[2])) :
    ∃ w : ℤ_[2], (2 : ℤ_[2]) ^ 2 ∣ 39 - z * w := by
  obtain ⟨w, hw⟩ := exists_twoAdic_oddDoubleFactorial_limit
  have h : (2 : ℤ_[2]) ^ 2 ∣
      ((((oddPart (8 !) : ℤ) - (oddPart (4 !) : ℤ)) / 8 : ℤ) : ℤ_[2]) - z * w :=
    oddPart_factorial_difference_congr_product z w hz hw 3 le_rfl
  rw [normalized_difference_at_three, Int.cast_ofNat] at h
  exact ⟨w, h⟩

-- Compute the translation and the negated product independently modulo 4.
-- The two blocks give 0 - 3, while the factorials give -(3 * 13).
example :
    (stableBits 5 2 : ZMod 4) - (unstableBits 4 2 : ZMod 4) = 1 ∧
      -((oddPart (4 !) : ZMod 4) * (↑(((oddDoubleFactorial 3 : ℤ) - 1) / 8) : ZMod 4)) = 1 := by
  constructor
  · rw [stableBits_five_two, unstableBits_four_two]
    decide
  · rw [oddPart_four_factorial, oddDoubleFactorial_three]
    decide

example (K z w : ℤ_[2])
    (hK : ∀ d e : ℕ, d < e →
      (2 : ℤ_[2]) ^ d ∣ (unstableBits e d : ℤ_[2]) + K - (stableBits (e + 1) d : ℤ_[2]))
    (hz : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ e ∣ z - (oddPart (Nat.factorial (2 ^ (e - 1))) : ℤ_[2]))
    (hw : ∀ e : ℕ, 3 ≤ e →
      (2 : ℤ_[2]) ^ (e - 1) ∣ w -
        (↑(((oddDoubleFactorial e : ℤ) - 1) / (2 : ℤ) ^ e) : ℤ_[2])) :
    K + z * w = 0 := by
  rw [unstable_translation_eq_neg_product K z w hK hz hw, neg_mul, neg_add_cancel]
