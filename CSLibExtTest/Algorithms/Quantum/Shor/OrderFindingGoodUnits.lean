/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.Shor.OrderFindingGoodUnits

import Mathlib.Tactic.NormNum

/-!
# Tests for the corrected order-finding bound on good units

The bound in natural numbers for `15 = 3 * 5`, where `φ(15) = 8` and at least half of the units
are good, and for `315 = 3 ^ 2 * 5 * 7`, which has a repeated prime factor, where at least three
quarters are good. For `N = 1` the conclusion holds with both sides `0`, though the theorem asks
for `1 < N`.
-/

open MathlibExt.QuantumInformation.NielsenChuang.Chapter5Wanted Finset

/-- For `15 = 3 * 5`, at least half of the `8` units are good. -/
example : 8 ≤ 2 * #{x : (ZMod 15)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  have hcard : (15 : ℕ).primeFactors.card = 2 := by
    change ((3 * 5 : ℕ)).primeFactors.card = 2
    rw [(show Nat.Coprime 3 5 by decide).primeFactors_mul,
      (show Nat.Prime 3 by decide).primeFactors, (show Nat.Prime 5 by decide).primeFactors]
    decide
  have htot : (15 : ℕ).totient = 8 := by decide
  simpa [hcard, htot] using orderFinding_good_units_card_ge (N := 15) (by decide) (by decide)

/-- For `315 = 3 ^ 2 * 5 * 7`, at least three quarters of the `144` units are good. -/
example : 3 * 144 ≤ 4 * #{x : (ZMod 315)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  have hcard : (315 : ℕ).primeFactors.card = 3 := by
    change ((3 ^ 2 * 5 * 7 : ℕ)).primeFactors.card = 3
    rw [(show Nat.Coprime (3 ^ 2 * 5) 7 by decide).primeFactors_mul,
      (show Nat.Coprime (3 ^ 2) 5 by decide).primeFactors_mul,
      Nat.primeFactors_prime_pow (by decide) (show Nat.Prime 3 by decide),
      (show Nat.Prime 5 by decide).primeFactors, (show Nat.Prime 7 by decide).primeFactors]
    decide
  have htot : (315 : ℕ).totient = 144 := by
    change (3 ^ 2 * 5 * 7 : ℕ).totient = 144
    rw [Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      Nat.totient_prime_pow (by decide) (by decide), Nat.totient_prime (by decide),
      Nat.totient_prime (by decide)]
    rfl
  simpa [hcard, htot] using orderFinding_good_units_card_ge (N := 315) (by decide) (by decide)

/-- For `N = 1` both sides are `0`: `1` has no prime factor, and `2 ^ (0 - 1) - 1 = 0` in natural
numbers. -/
example : (2 ^ ((1 : ℕ).primeFactors.card - 1) - 1) * (1 : ℕ).totient ≤
    2 ^ ((1 : ℕ).primeFactors.card - 1) *
      #{x : (ZMod 1)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  simp

#print axioms orderFinding_good_units_card_ge
