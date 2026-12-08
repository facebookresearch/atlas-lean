/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA363983.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA363983

example : alternatingTripleBinomialSum 0 = 1 := by decide
example : alternatingTripleBinomialSum 1 = 2 := by decide
example : alternatingTripleBinomialSum 2 = 14 := by decide
example : alternatingTripleBinomialSum 3 = 128 := by decide

example (h : alternating_triple_binomial_supercongruence) :
    Int.ModEq (5 ^ 3) (alternatingTripleBinomialSum 10) (alternatingTripleBinomialSum 2) := by
  have claim : ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      Int.ModEq (p ^ (3 * r)) (alternatingTripleBinomialSum (n * p ^ r))
        (alternatingTripleBinomialSum (n * p ^ (r - 1))) := h
  exact claim 5 2 1 (by decide) (by decide) (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : alternating_triple_binomial_supercongruence) :
    (∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    Int.ModEq (p ^ (3 * r)) (alternatingTripleBinomialSum (n * p ^ r))
      (alternatingTripleBinomialSum (n * p ^ (r - 1)))) := by
  exact h

example (h :
    (∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    Int.ModEq (p ^ (3 * r)) (alternatingTripleBinomialSum (n * p ^ r))
      (alternatingTripleBinomialSum (n * p ^ (r - 1))))) :
        alternating_triple_binomial_supercongruence := by
  exact h
