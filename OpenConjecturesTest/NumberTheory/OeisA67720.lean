/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA67720.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA67720

example : Nat.totient (0 ^ 2 + 1) ≠ 0 * Nat.totient (0 + 1) := by decide
example : Nat.totient (1 ^ 2 + 1) = 1 * Nat.totient (1 + 1) := by decide
example : Nat.totient (8 ^ 2 + 1) = 8 * Nat.totient (8 + 1) := by decide
example : ¬ Nat.Prime (8 + 1) := by decide
example (h : prime_successor_of_totient_square_identity) : Nat.Prime 3 := by
  have claim : ∀ k : ℕ, Nat.totient (k ^ 2 + 1) = k * Nat.totient (k + 1) →
      k ≠ 8 → (k + 1).Prime := h
  exact claim 2 (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : prime_successor_of_totient_square_identity) :
    (∀ k : ℕ, Nat.totient (k ^ 2 + 1) = k * Nat.totient (k + 1) →
    k ≠ 8 → (k + 1).Prime) := by
  exact h

example (h :
    (∀ k : ℕ, Nat.totient (k ^ 2 + 1) = k * Nat.totient (k + 1) →
    k ≠ 8 → (k + 1).Prime)) : prime_successor_of_totient_square_identity := by
  exact h

-- A070689 consists of k with both k+1 and k^2+1 prime (archived revision 30).
example (k : ℕ) (hi : Nat.totient (k ^ 2 + 1) = k * Nat.totient (k + 1))
    (hp : Nat.Prime (k + 1)) : Nat.Prime (k ^ 2 + 1) := by
  apply (Nat.totient_eq_iff_prime (by positivity : 0 < k ^ 2 + 1)).mp
  rw [hi, Nat.totient_prime hp]
  simp [pow_two]
example (h : prime_successor_of_totient_square_identity) :
    ∀ k : ℕ, Nat.totient (k ^ 2 + 1) = k * Nat.totient (k + 1) → k ≠ 8 →
      Nat.Prime (k + 1) ∧ Nat.Prime (k ^ 2 + 1) := by
  have claim : ∀ k : ℕ, Nat.totient (k ^ 2 + 1) = k * Nat.totient (k + 1) →
      k ≠ 8 → Nat.Prime (k + 1) := h
  intro k hi hk
  have hp := claim k hi hk
  refine ⟨hp, ?_⟩
  apply (Nat.totient_eq_iff_prime (by positivity : 0 < k ^ 2 + 1)).mp
  rw [hi, Nat.totient_prime hp]
  simp [pow_two]
