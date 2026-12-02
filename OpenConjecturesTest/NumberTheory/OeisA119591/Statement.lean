/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA119591.Statement

open OpenConjectures.NumberTheory.OeisA119591


example : leastPrimeExponent 0 = 0 := by simp [leastPrimeExponent]
example : leastPrimeExponent 1 = 0 := by simp [leastPrimeExponent]
example (h : powerPrimeExists) : ∃ k > 0, (2*2^k-1).Prime := h 2 (by decide)
example : ¬ (2 * 1^3 - 1 : ℕ).Prime := by decide


example : leastPrimeExponent 2 = 1 := by
  simp only [leastPrimeExponent, show (2 : ℕ) ≥ 2 by decide]
  apply IsLeast.csInf_eq
  exact ⟨by decide, fun k hk => hk.1⟩


example (k : ℕ) : ¬ (2 * 1^k - 1 : ℕ).Prime := by simpa only [one_pow, mul_one, show (2 - 1 : ℕ) = 1 by decide] using Nat.not_prime_one
example : powerPrimeExists ↔
    ∀ n : ℕ, n ≥ 2 → ∃ k : ℕ, 0 < k ∧ (2 * n^k - 1).Prime := Iff.rfl
