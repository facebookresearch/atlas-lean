/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA357960.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA357960

example : aperyPowerProduct 0 = 0 := by decide
example : aperyPowerProduct 1 = 729 := by decide
example : aperyPowerProduct 2 = 147018378125 := by decide
example : aperyPowerProduct 3 = 20917910914764786689697 := by decide

example : Nat.ModEq (3 ^ 5) (aperyPowerProduct 3) (aperyPowerProduct 1) := by
  decide +kernel
example (h : apery_power_product_prime_power_congruence) :
    Nat.ModEq (3 ^ 9) (aperyPowerProduct 9) (aperyPowerProduct 3) := by
  have claim : ∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
      Nat.ModEq (p ^ (3 * r + 3)) (aperyPowerProduct (p ^ r))
        (aperyPowerProduct (p ^ (r - 1))) := h
  exact claim 3 2 (by decide) (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : apery_power_product_prime_congruence) :
    (∀ p : ℕ, p.Prime → 3 ≤ p →
    Nat.ModEq (p ^ 5) (aperyPowerProduct p) (aperyPowerProduct 1)) := by
  exact h

example (h :
    (∀ p : ℕ, p.Prime → 3 ≤ p →
    Nat.ModEq (p ^ 5) (aperyPowerProduct p) (aperyPowerProduct 1))) :
      apery_power_product_prime_congruence := by
  exact h

example (h : apery_power_product_prime_power_congruence) :
    (∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (aperyPowerProduct (p ^ r))
      (aperyPowerProduct (p ^ (r - 1)))) := by
  exact h

example (h :
    (∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (aperyPowerProduct (p ^ r))
      (aperyPowerProduct (p ^ (r - 1))))) : apery_power_product_prime_power_congruence := by
  exact h
