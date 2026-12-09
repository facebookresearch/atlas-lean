/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.CyclicOrderPQ

/-! # Regression tests for groups of order `p * q` -/

set_option warningAsError true
set_option linter.style.longLine true

example :
    IsCyclic (Multiplicative (ZMod 15)) ∧
      Nonempty (Multiplicative (ZMod 15) ≃*
        Multiplicative (ZMod 5) × Multiplicative (ZMod 3)) := by
  have hcard : Nat.card (Multiplicative (ZMod 15)) = 3 * 5 := by
    change Nat.card (ZMod 15) = 15
    rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨hcyc, hprod, _⟩ := isCyclic_of_prime_mul_prime_card
    (p := 3) (q := 5) (by decide) (by decide) (by decide) hcard (by decide)
  exact ⟨hcyc, hprod⟩

example :
    Nonempty ((Multiplicative (ZMod 5) × Multiplicative (ZMod 3)) ≃*
      Multiplicative (ZMod 15)) := by
  have hcard : Nat.card (Multiplicative (ZMod 5) × Multiplicative (ZMod 3)) = 3 * 5 := by
    rw [Nat.card_prod]
    change Nat.card (ZMod 5) * Nat.card (ZMod 3) = 3 * 5
    simp only [Nat.card_eq_fintype_card, ZMod.card]
  exact (isCyclic_of_prime_mul_prime_card
    (p := 3) (q := 5) (by decide) (by decide) (by decide) hcard (by decide)).2.2
