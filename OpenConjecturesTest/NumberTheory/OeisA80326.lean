/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA80326.Statement
public import Mathlib.Tactic.NormNum
public meta import OpenConjectures.NumberTheory.OeisA80326.Statement


@[expose] public section

open OpenConjectures.NumberTheory.OeisA80326

-- Evaluated finite check, with no theorem or general-conjecture proof supplied.
run_cmd do
  unless mobiusPowerTerm 1 == 1 do
    throwError "Möbius source-value check failed"
-- Evaluated finite check, with no theorem or general-conjecture proof supplied.
run_cmd do
  unless mobiusPowerTerm 2 == (1 : ℚ) / 2 do
    throwError "Möbius source-value check failed"
-- Evaluated finite check, with no theorem or general-conjecture proof supplied.
run_cmd do
  unless mobiusPowerTerm 4 == 1 do
    throwError "Möbius source-value check failed"
-- Evaluated finite check, with no theorem or general-conjecture proof supplied.
run_cmd do
  unless mobiusPowerTerm 6 == 6 do
    throwError "Möbius source-value check failed"
-- Evaluated finite check, with no theorem or general-conjecture proof supplied.
run_cmd do
  unless mobiusPowerSumDenominator 0 == 1 do
    throwError "Möbius source-value check failed"
-- Evaluated finite check, with no theorem or general-conjecture proof supplied.
run_cmd do
  unless mobiusPowerSumDenominator 3 == 6 do
    throwError "Möbius source-value check failed"
-- Evaluated finite check, with no theorem or general-conjecture proof supplied.
run_cmd do
  unless mobiusPowerSumDenominator 5 == 30 do
    throwError "Möbius source-value check failed"
example (h : mobius_power_sum_full_denominator_infinitely_often) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ mobiusPowerSumDenominator n = primorial n := by
  have infinitely_many : Set.Infinite {n : ℕ | mobiusPowerSumDenominator n = primorial n} := h
  rcases infinitely_many.exists_gt N with ⟨n, hn, hN⟩
  exact ⟨n, hN, hn⟩

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : mobius_power_sum_full_denominator_infinitely_often) :
    (Set.Infinite {n : ℕ | mobiusPowerSumDenominator n = primorial n}) := by
  exact h

example (h :
    (Set.Infinite {n : ℕ | mobiusPowerSumDenominator n = primorial n})) :
      mobius_power_sum_full_denominator_infinitely_often := by
  exact h

run_cmd do
  unless mobiusPowerSumDenominator 1 == 1 do
    throwError "Möbius denominator endpoint check failed"
