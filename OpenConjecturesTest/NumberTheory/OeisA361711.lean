/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA361711.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA361711

example : alternatingBinomialSquareSum 0 = 0 := by decide
example : alternatingBinomialSquareSum 1 = 1 := by decide
example : alternatingBinomialSquareSum 2 = 1 := by decide
example : alternatingBinomialSquareSum 3 = -8 := by decide

example (h : alternating_binomial_square_prime_power_congruence) :
    Int.ModEq (5 ^ 3) (alternatingBinomialSquareSum 5) (alternatingBinomialSquareSum 1) := by
  have claim : ∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k →
      Int.ModEq (p ^ (3 * k)) (alternatingBinomialSquareSum (p ^ k))
        (alternatingBinomialSquareSum (p ^ (k - 1))) := h
  exact claim 5 1 (by decide) (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : alternating_binomial_square_prime_power_congruence) :
    (∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k →
    Int.ModEq (p ^ (3 * k)) (alternatingBinomialSquareSum (p ^ k))
      (alternatingBinomialSquareSum (p ^ (k - 1)))) := by
  exact h

example (h :
    (∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k →
    Int.ModEq (p ^ (3 * k)) (alternatingBinomialSquareSum (p ^ k))
      (alternatingBinomialSquareSum (p ^ (k - 1))))) :
        alternating_binomial_square_prime_power_congruence := by
  exact h
