/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ErdosProblem364Strong.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ErdosProblem364Strong

example : ¬ Nat.IsKFull 2 0 := Nat.not_isKFull_zero 2
example : Nat.IsKFull 2 1 := Nat.isKFull_one 2

example (h : powerful_second_successor_gap_lower_bound) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      (Nat.nth (Nat.IsKFull 2) (k + 2) - Nat.nth (Nat.IsKFull 2) k : ℝ) >
        (Nat.nth (Nat.IsKFull 2) k : ℝ) ^ c := by
  rcases h with ⟨c, hc, hgap⟩
  exact ⟨c, hc, hgap⟩

-- The enumeration begins with 1, not the totalized value 0.
example : Nat.nth (Nat.IsKFull 2) 0 = 1 := by
  rw [Nat.nth_zero]
  apply IsLeast.csInf_eq
  refine ⟨Nat.isKFull_one 2, ?_⟩
  intro n hn
  exact Nat.one_le_iff_ne_zero.mpr hn.1
