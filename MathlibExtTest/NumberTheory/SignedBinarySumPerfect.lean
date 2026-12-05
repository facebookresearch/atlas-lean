/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignedBinarySumPerfect
import Mathlib.Tactic.NormNum

/-!
# Tests for `SignedBinarySumPerfect`

Exercises:
* Infinitude of `{-1, 1}`-perfect and `{-1, 3}`-perfect positive integers.
* Positive case of Theorem 15: `d = 3` (odd, non-square) yields `{-1, 1}`-perfect `2^k * 3`
  for all large `k`.
* Negative case of Theorem 15: `2^k * 9` is never `{-1, 1}`-perfect for any `k` since `9 = 3^2`.
-/

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.SignedBinarySumPerfect

example : {n : ℕ | IsSPerfect {-1, (1 : ℤ)} n}.Infinite :=
  setOf_isSPerfect_neg_one_infinite 1 le_rfl

example : {n : ℕ | IsSPerfect {-1, (3 : ℤ)} n}.Infinite :=
  setOf_isSPerfect_neg_one_infinite 3 (by norm_num)

example : ∃ K, ∀ k ≥ K, IsSPerfect {-1, 1} (2 ^ k * 3) :=
  isSPerfect_neg_one_one_two_pow_mul_iff.1 3 ⟨1, by norm_num⟩ (by
    rintro ⟨r, hr⟩
    have : r ≤ 2 := by nlinarith
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> omega)

example (k : ℕ) : ¬ IsSPerfect {-1, 1} (2 ^ k * 9) := by
  intro h
  exact isSPerfect_neg_one_one_two_pow_mul_iff.2 k 9 (by norm_num) h ⟨3, by norm_num⟩

end MathlibExtTest.NumberTheory.SignedBinarySumPerfect
