/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA374605.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA374605

example : weightedAperyBinomialSum 0 = 1 := by decide
example : weightedAperyBinomialSum 1 = 13 := by decide
example : weightedAperyBinomialSum 2 = 621 := by decide
example : weightedAperyBinomialSum 3 = 40864 := by decide

-- Both endpoints are present: p=5 gives [4,4], and p=7 gives [5,6].
example : (2 * 5 + 3) / 3 = (4 : ℕ) := by decide
example : (2 * 7 + 3) / 3 = (5 : ℕ) := by decide
example (h : apery_weighted_interval_prime_cube_divisibility) :
    5 ^ 3 ∣ weightedAperyBinomialSum 4 := by
  have claim : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ,
      (2 * p + 3) / 3 ≤ n → n ≤ p - 1 → p ^ 3 ∣ weightedAperyBinomialSum n := h
  exact claim 5 (by decide) (by decide) 4 (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : apery_weighted_interval_prime_cube_divisibility) :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ,
    (2 * p + 3) / 3 ≤ n → n ≤ p - 1 → p ^ 3 ∣ weightedAperyBinomialSum n) := by
  exact h

example (h :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ,
    (2 * p + 3) / 3 ≤ n → n ≤ p - 1 → p ^ 3 ∣ weightedAperyBinomialSum n)) :
      apery_weighted_interval_prime_cube_divisibility := by
  exact h
