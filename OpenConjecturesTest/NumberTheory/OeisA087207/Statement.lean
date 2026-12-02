/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.Prime
import OpenConjectures.NumberTheory.OeisA087207.Statement

open OpenConjectures.NumberTheory.OeisA087207

example : a 0 = 0 := by simp [a]
example : a 2 = 1 := by
  norm_num [a, Nat.primeFactors, Nat.primeFactorsList_prime (by decide : Nat.Prime 2),
    Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

example (h : primeFactorIterationTerminates) : ∃ k : ℕ, a^[k] 6 = 0 := h 6


example : a 4 = 1 := by
  have hf : Nat.primeFactors 4 = {2} := by
    simpa using Nat.primeFactors_prime_pow (p := 2) (k := 2) (by decide) (by decide : Nat.Prime 2)
  norm_num [a, hf, Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
example : a 6 = 3 := by
  have hf : Nat.primeFactors 6 = {2,3} := by
    change Nat.primeFactors (2*3) = {2,3}
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide : Nat.Prime 2),
      Nat.Prime.primeFactors (by decide : Nat.Prime 3)]
    rfl
  norm_num [a, hf, Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
