/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicFibonacciQuotientsAndTheLucasCounterexamples

open MetaMathlibExt

example : ¬∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib (2 ^ 8) / Nat.fib (2 ^ (8 - 1)) ∧ p % 5 = 2 := by
  have H := dyadic_fibonacci_quotient_counterexamples.2.2.2.2.2.2 8 (by decide) (by decide)
  exact fun E ↦ (by decide : ¬8 ≤ 7) (H.mp E)
