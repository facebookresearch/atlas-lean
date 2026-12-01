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

private theorem factorization_eight_factorial : (8 !).factorization 2 = 7 := by
  rw [Nat.factorization_factorial (b := 4) Nat.prime_two (by decide)]
  norm_num [Finset.sum_Ico_succ_top]

-- At the smallest positive width and eligible exponent, the offset sends 0 to 1.
example : (unstableBits 2 1 : ZMod 2) + 1 = (stableBits 3 1 : ZMod 2) := by
  have h₄ : (4 !).factorization 2 = 3 := by
    rw [Nat.factorization_factorial (b := 3) Nat.prime_two (by decide)]
    norm_num [Finset.sum_Ico_succ_top]
  rw [unstableBits_eq, stableBits_eq, show (2 : ℕ) ^ 2 = 4 by decide,
    show (2 : ℕ) ^ (3 + 1 - 1) = 8 by decide, oddPart_eq, oddPart_eq, h₄,
    factorization_eight_factorial]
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
