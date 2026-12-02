/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OddWeirdNumberExistence.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.OddWeirdNumberExistence

example : Nat.Weird 70 := Nat.weird_seventy
example : ¬ Odd (70 : ℕ) := by decide
example : ¬ Nat.Weird 1 := by decide
example (h : odd_weird_number_exists) :
    ∃ n : ℕ, 0 < n ∧ Odd n ∧ n.Weird := by
  rcases h with ⟨n, hw, ho⟩
  exact ⟨n, hw.pos, ho, hw⟩
