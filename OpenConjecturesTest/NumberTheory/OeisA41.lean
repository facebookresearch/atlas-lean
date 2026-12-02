/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA41.Statement
public import Mathlib.Tactic.NormNum
public meta import OpenConjectures.NumberTheory.OeisA41.Statement


@[expose] public section

open OpenConjectures.NumberTheory.OeisA41

-- Evaluated partition counts are finite checks, not imported theorem certificates.
run_cmd do
  unless partitionNumber 0 == 1 && partitionNumber 1 == 1 do
    throwError "Partition counts at zero and one disagree with the source"
-- Evaluated finite check; it supplies no theorem or primality proof.
run_cmd do
  unless partitionNumber 2 == 2 do
    throwError "Finite source-value check failed: partitionNumber 2 == 2"
run_cmd do
  unless partitionNumber 3 == 3 do
    throwError "Finite source-value check failed: partitionNumber 3 == 3"
example : IsProperNaturalPower 4 := ⟨2, 2, by decide, by decide, by decide⟩
example : ¬ IsProperNaturalPower 1 := by
  rintro ⟨a, m, ha, hm, h⟩
  have := one_lt_pow₀ ha (by omega : m ≠ 0)
  omega
example (h : partition_numbers_not_proper_powers) : ¬ IsProperNaturalPower (partitionNumber 4) := by
  have claim : ∀ n : ℕ, ¬ IsProperNaturalPower (partitionNumber n) := h
  exact claim 4

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : partition_numbers_not_proper_powers) :
    (∀ n : ℕ, ¬ IsProperNaturalPower (partitionNumber n)) := by
  exact h

example (h :
    (∀ n : ℕ, ¬ IsProperNaturalPower (partitionNumber n))) : partition_numbers_not_proper_powers
      := by
  exact h

-- Exponent one must not turn a prime into a proper power.
example : ¬ IsProperNaturalPower 2 := by
  rintro ⟨a, m, ha, hm, heq⟩
  have hbase : 2 ≤ a := by omega
  have hexponent : 2 ≤ m := by omega
  have hp : (4 : ℕ) ≤ a ^ m := by
    calc
      4 = (2 : ℕ) ^ 2 := by decide
      _ ≤ a ^ 2 := Nat.pow_le_pow_left hbase 2
      _ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hexponent
  omega
