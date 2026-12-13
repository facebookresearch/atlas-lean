/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SixOrdersOfTheModuloEightPrimeRace

import Mathlib

example : Nat.primeCountingMod 5000 8 1 = 161 ∧ Nat.primeCountingMod 5000 8 7 = 171 := by
  have h := MetaMathlibExt.six_orders_of_the_modulo_eight_prime_race.2.2.2.2.2.2
  exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2⟩

example (x : ℕ) (hx : 23 ≤ x) (hX : x ≤ 5000) :
    Nat.primeCountingMod x 8 1 < Nat.primeCountingMod x 8 5 :=
  (MetaMathlibExt.six_orders_of_the_modulo_eight_prime_race.2.2.2.1 x hx hX).2.1
