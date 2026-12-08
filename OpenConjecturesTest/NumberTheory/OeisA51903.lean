/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA51903.Statement
public import Mathlib.Tactic.NormNum
public meta import OpenConjectures.NumberTheory.OeisA51903.Statement


@[expose] public section

open OpenConjectures.NumberTheory.OeisA51903

-- Evaluated finite check; it supplies no theorem or primality proof.
run_cmd do
  unless maxPrimeExponent 0 == 0 do
    throwError "Finite source-value check failed: maxPrimeExponent 0 == 0"
run_cmd do
  unless maxPrimeExponent 1 == 0 do
    throwError "Finite source-value check failed: maxPrimeExponent 1 == 0"
run_cmd do
  unless maxPrimeExponent 8 == 3 do
    throwError "Finite source-value check failed: maxPrimeExponent 8 == 3"
run_cmd do
  unless maxPrimeExponent 12 == 2 do
    throwError "Finite source-value check failed: maxPrimeExponent 12 == 2"
run_cmd do
  unless maxPrimeExponent 36 == 2 do
    throwError "Finite source-value check failed: maxPrimeExponent 36 == 2"
run_cmd do
  unless (2 ^ 9 % 9 : ℕ) != 2 ^ maxPrimeExponent 9 % 9 do
    throwError "Finite source-value check failed: (2 ^ 9 % 9 : ℕ) != 2 ^ maxPrimeExponent 9 % 9"
-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : composite_totient_max_exponent_congruence_exists) :
    (∃ n : ℕ, 4 < n ∧ ¬ n.Prime ∧ Nat.ModEq n.totient n (maxPrimeExponent n)) := by
  exact h

example (h :
    (∃ n : ℕ, 4 < n ∧ ¬ n.Prime ∧ Nat.ModEq n.totient n (maxPrimeExponent n))) :
      composite_totient_max_exponent_congruence_exists := by
  exact h
