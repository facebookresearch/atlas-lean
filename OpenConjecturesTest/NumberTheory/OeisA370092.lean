/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA370092.Statement
public import Mathlib.Tactic.NormNum
public meta import OpenConjectures.NumberTheory.OeisA370092.Statement


@[expose] public section

open OpenConjectures.NumberTheory.OeisA370092

example : exponentialRecurrenceCoefficient 1 = 2 := by decide
example : exponentialRecurrenceCoefficient 2 = -2 := by decide
example : exponentialRecurrenceCoefficient 3 = 5 := by decide
-- Evaluated finite source value; no general periodicity proof is supplied.
run_cmd do
  unless signedExponentialBinomialRecurrence 0 == 1 do
    throwError "Integer recurrence source value failed"
-- Evaluated finite source value; no general periodicity proof is supplied.
run_cmd do
  unless signedExponentialBinomialRecurrence 1 == 1 do
    throwError "Integer recurrence source value failed"
-- Evaluated finite source value; no general periodicity proof is supplied.
run_cmd do
  unless signedExponentialBinomialRecurrence 2 == 3 do
    throwError "Integer recurrence source value failed"
-- Evaluated finite source value; no general periodicity proof is supplied.
run_cmd do
  unless signedExponentialBinomialRecurrence 3 == 16 do
    throwError "Integer recurrence source value failed"
-- Evaluated finite source value; no general periodicity proof is supplied.
run_cmd do
  unless signedExponentialBinomialRecurrence 4 == 105 do
    throwError "Integer recurrence source value failed"
example (h : signed_exponential_recurrence_eventual_periodicity) :
    ∃ P : ℕ, 0 < P ∧ P ∣ 4 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Int.ModEq 10 (signedExponentialBinomialRecurrence (n + P))
        (signedExponentialBinomialRecurrence n) := by
  have source_claim : ∀ k : ℕ, 2 < k → ∃ P : ℕ, 0 < P ∧ P ∣ k.totient ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Int.ModEq k (signedExponentialBinomialRecurrence (n + P))
          (signedExponentialBinomialRecurrence n) := h
  exact source_claim 10 (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : signed_exponential_recurrence_eventual_periodicity) :
    (∀ k : ℕ, 2 < k → ∃ P : ℕ, 0 < P ∧ P ∣ k.totient ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Int.ModEq k (signedExponentialBinomialRecurrence (n + P))
        (signedExponentialBinomialRecurrence n)) := by
  exact h

example (h :
    (∀ k : ℕ, 2 < k → ∃ P : ℕ, 0 < P ∧ P ∣ k.totient ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Int.ModEq k (signedExponentialBinomialRecurrence (n + P))
        (signedExponentialBinomialRecurrence n))) :
          signed_exponential_recurrence_eventual_periodicity := by
  exact h
