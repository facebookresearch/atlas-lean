/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumTwoErrorLarge

/-!
# Concrete modular product sums and large-error witnesses

Tests evaluate modular product sums and a nonzero error on a small odd modulus, and derive
large-error witnesses on unbounded odd moduli and odd composite moduli.
-/

namespace MathlibExtTest.NumberTheory.ModularInverseProductMeanModularProductSumTwoErrorLarge

open Finset MetaMathlibExt

example : modularProductSum 2 5 2 = 28 := by decide

example : modularProductSum 3 5 1 = 241 := by decide

example : ∃ m ∈ Icc 1 5, Nat.Coprime m 5 ∧
    (modularProductSum 2 5 m : ℝ) - (5 : ℝ) ^ 2 * Nat.totient 5 / 4 ≠ 0 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hsum : modularProductSum 2 5 2 = 28 := by decide
  have htotient : Nat.totient 5 = 4 := by decide
  rw [hsum, htotient]
  norm_num

example : ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 3 ≤ n ∧ Odd n ∧
    ∃ m ∈ Icc 1 n, Nat.Coprime m n ∧
      c * (n : ℝ) ^ ((3 : ℝ) / 2) * n.totient ≤
        |(modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4| := by
  obtain ⟨c, hc, N, hN⟩ := modularProductSum_two_error_large
  refine ⟨c, hc, ?_⟩
  intro K
  let n := 2 * (N + K) + 3
  have hn : Odd n := ⟨N + K + 1, by dsimp [n]; omega⟩
  refine ⟨n, by dsimp [n]; omega, by dsimp [n]; omega, hn, ?_⟩
  exact hN n (by dsimp [n]; omega) hn

example : ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 9 ≤ n ∧ 9 ∣ n ∧ Odd n ∧
    ∃ m ∈ Icc 1 n, Nat.Coprime m n ∧
      c * (n : ℝ) ^ ((3 : ℝ) / 2) * n.totient ≤
        |(modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4| := by
  obtain ⟨c, hc, N, hN⟩ := modularProductSum_two_error_large
  refine ⟨c, hc, ?_⟩
  intro K
  let n := 9 * (2 * (N + K) + 1)
  have hn : Odd n := ⟨9 * (N + K) + 4, by dsimp [n]; omega⟩
  refine ⟨n, by dsimp [n]; omega, by dsimp [n]; omega,
    ⟨2 * (N + K) + 1, rfl⟩, hn, ?_⟩
  exact hN n (by dsimp [n]; omega) hn

end MathlibExtTest.NumberTheory.ModularInverseProductMeanModularProductSumTwoErrorLarge
