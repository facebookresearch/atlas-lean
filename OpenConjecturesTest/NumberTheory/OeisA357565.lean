/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA357565.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA357565

example : weightedMultichooseSum 0 = 5 := by
  simp only [weightedMultichooseSum, Nat.multichoose_eq]
  decide +kernel
example : weightedMultichooseSum 1 = 10 := by
  simp only [weightedMultichooseSum, Nat.multichoose_eq]
  decide +kernel
example : weightedMultichooseSum 2 = 114 := by
  simp only [weightedMultichooseSum, Nat.multichoose_eq]
  decide +kernel
example : weightedMultichooseSum 3 = 2926 := by
  simp only [weightedMultichooseSum, Nat.multichoose_eq]
  decide +kernel

example : Nat.ModEq (3 ^ 9) (weightedMultichooseSum 9) (weightedMultichooseSum 3) := by
  simp only [weightedMultichooseSum, Nat.multichoose_eq]
  decide +kernel
example (h : weighted_multichoose_prime_power_congruence) :
    Nat.ModEq (3 ^ 9) (weightedMultichooseSum 9) (weightedMultichooseSum 3) := by
  have claim : ∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
      Nat.ModEq (p ^ (3 * r + 3)) (weightedMultichooseSum (p ^ r))
        (weightedMultichooseSum (p ^ (r - 1))) := h
  exact claim 3 2 (by decide) (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : weighted_multichoose_prime_power_congruence) :
    (∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (weightedMultichooseSum (p ^ r))
      (weightedMultichooseSum (p ^ (r - 1)))) := by
  exact h

example (h :
    (∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (weightedMultichooseSum (p ^ r))
      (weightedMultichooseSum (p ^ (r - 1))))) : weighted_multichoose_prime_power_congruence := by
  exact h
