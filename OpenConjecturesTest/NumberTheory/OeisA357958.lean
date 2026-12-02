/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA357958.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA357958

example : aperyLinearCombination 0 = 19 := by decide
example : aperyLinearCombination 1 = 39 := by decide
example : aperyLinearCombination 2 = 407 := by decide
example : aperyLinearCombination 3 = 7491 := by decide

example : ¬ Nat.ModEq (3 ^ 5) (aperyLinearCombination 3)
    (aperyLinearCombination 1) := by decide
example : Nat.ModEq (5 ^ 5) (aperyLinearCombination 5) (aperyLinearCombination 1) := by
  decide +kernel
example (h : apery_linear_combination_prime_power_congruence) :
    Nat.ModEq (3 ^ 9) (aperyLinearCombination 9) (aperyLinearCombination 3) := by
  have claim : ∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
      Nat.ModEq (p ^ (3 * r + 3)) (aperyLinearCombination (p ^ r))
        (aperyLinearCombination (p ^ (r - 1))) := h
  exact claim 3 2 (by decide) (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : apery_linear_combination_prime_congruence) :
    (∀ p : ℕ, p.Prime → 5 ≤ p →
    Nat.ModEq (p ^ 5) (aperyLinearCombination p) (aperyLinearCombination 1)) := by
  exact h

example (h :
    (∀ p : ℕ, p.Prime → 5 ≤ p →
    Nat.ModEq (p ^ 5) (aperyLinearCombination p) (aperyLinearCombination 1))) :
      apery_linear_combination_prime_congruence := by
  exact h

example (h : apery_linear_combination_prime_power_congruence) :
    (∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (aperyLinearCombination (p ^ r))
      (aperyLinearCombination (p ^ (r - 1)))) := by
  exact h

example (h :
    (∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (aperyLinearCombination (p ^ r))
      (aperyLinearCombination (p ^ (r - 1))))) : apery_linear_combination_prime_power_congruence
        := by
  exact h
