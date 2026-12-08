/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA76495.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA76495

example : ArithmeticFunction.sigma 1 1 % 1 = 0 := by decide
example : ArithmeticFunction.sigma 1 4 % 4 = 3 := by decide
example : ArithmeticFunction.sigma 1 9 % 9 = 4 := by decide
example (h : divisor_sum_remainder_five_impossible) :
    ¬ ∃ n : ℕ, 0 < n ∧ ArithmeticFunction.sigma 1 n % n = 5 := by
  have source_claim : ∀ n : ℕ, 0 < n → ArithmeticFunction.sigma 1 n % n ≠ 5 := h
  rintro ⟨n, hn, heq⟩
  exact source_claim n hn heq

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : divisor_sum_remainder_five_impossible) :
    (∀ n : ℕ, 0 < n → ArithmeticFunction.sigma 1 n % n ≠ 5) := by
  exact h

example (h :
    (∀ n : ℕ, 0 < n → ArithmeticFunction.sigma 1 n % n ≠ 5)) :
      divisor_sum_remainder_five_impossible := by
  exact h
