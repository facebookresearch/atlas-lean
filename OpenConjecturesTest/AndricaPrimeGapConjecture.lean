/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import OpenConjectures.NumberTheory.AndricaPrimeGapConjecture.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! External source interfaces and concrete boundary checks. -/

namespace OpenConjecturesTest.AndricaPrimeGapConjecture

open OpenConjectures.NumberTheory.AndricaPrimeGapConjecture

/-- Reindex the source's one-based prime enumeration, rather than omit its first pair. -/
theorem source_indexing : conjecture ↔
    ∀ n : ℕ, 1 ≤ n →
      Real.sqrt (((Nat.nth Nat.Prime n : ℕ)) : ℝ) -
        Real.sqrt (((Nat.nth Nat.Prime (n - 1) : ℕ)) : ℝ) < 1 := by
  constructor
  · intro h n hn
    have he : n - 1 + 1 = n := by omega
    simpa only [he] using h (n - 1)
  · intro h k
    simpa using h (k + 1) (by omega)

example : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
example : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three

/-- The first prime gap satisfies the strict real-square-root inequality. -/
theorem first_pair : Real.sqrt (3 : ℝ) - Real.sqrt (2 : ℝ) < 1 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hp2 := Real.sqrt_nonneg (2 : ℝ)
  have hp3 := Real.sqrt_nonneg (3 : ℝ)
  have hlo : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt (3 : ℝ) < 2 := by nlinarith
  linarith

end OpenConjecturesTest.AndricaPrimeGapConjecture
