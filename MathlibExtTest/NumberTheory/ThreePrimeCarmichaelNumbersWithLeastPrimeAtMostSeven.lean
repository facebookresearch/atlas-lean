/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreePrimeCarmichaelNumbersWithLeastPrimeAtMostSeven

open MetaMathlibExt

example : Nat.IsCarmichael (7 * 73 * 103) := by
  apply (three_prime_carmichael_least_prime_at_most_seven
    (p := 7) (q := 73) (r := 103) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2
  decide

example {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h₁ : 3 < q) (h₂ : q < r)
    (h : Nat.IsCarmichael (3 * q * r)) : 3 * q * r = 561 := by
  have H := (three_prime_carmichael_least_prime_at_most_seven
    (by decide : Nat.Prime 3) hq hr h₁ h₂ (by decide)).1 h
  simpa using H
