/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThirdOrderPrimePowersNarayanaCowsNotIsSumOfTwoPrimePowersOfModEq

/-!
# Tests for Narayana's cows numbers that are not sums of two prime powers

The infinitude half supplies an index beyond any prescribed bound, and the congruence-class
half supplies such an index inside the class `137042` modulo `718391520`.
-/

namespace MathlibExtTest.NumberTheory.ThirdOrderPrimePowersNarayanaCowsNotIsSumOfTwoPrimePowersOfModEq

open MetaMathlibExt

-- The infinitude half supplies an index beyond any prescribed bound.
example (N : ℕ) :
    ∃ k : ℕ, N < k ∧ ¬ IsSumOfTwoPrimePowers (narayanaCowsSequence k : ℤ) := by
  obtain ⟨k, hk, hkN⟩ :=
    narayanaCows_not_isSumOfTwoPrimePowers_of_modEq.1.exists_notMem_finite (Set.finite_Iic N)
  exact ⟨k, by simpa using hkN, hk⟩

-- A client can choose an index in the class beyond both its bound and the supplied cutoff.
example (N : ℕ) : ∃ k : ℕ, N < k ∧ k ≡ 137042 [MOD 718391520] ∧
    ¬ IsSumOfTwoPrimePowers (narayanaCowsSequence k : ℤ) := by
  obtain ⟨K, hK⟩ := narayanaCows_not_isSumOfTwoPrimePowers_of_modEq.2
  let k := 137042 + (N + K + 1) * 718391520
  have hk : k ≡ 137042 [MOD 718391520] := Nat.add_mul_modulus_modEq_iff.mpr .rfl
  exact ⟨k, by dsimp [k]; omega, hk, hK k (by dsimp [k]; omega) hk⟩

end MathlibExtTest.NumberTheory.ThirdOrderPrimePowersNarayanaCowsNotIsSumOfTwoPrimePowersOfModEq
