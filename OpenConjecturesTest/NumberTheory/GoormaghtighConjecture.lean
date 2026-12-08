/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.GoormaghtighConjecture.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.GoormaghtighConjecture

example : repunit 2 0 = 0 := by decide
example : repunit 0 3 = 1 := by decide
example : repunit 1 3 = 3 := by decide
example : repunit 5 3 = 31 := by decide
example : repunit 2 5 = 31 := by decide
example : repunit 90 3 = 8191 := by decide
example : repunit 2 13 = 8191 := by decide
example : HasTwoNontrivialRepunitRepresentations 31 :=
  ⟨5, 2, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
example : HasTwoNontrivialRepunitRepresentations 8191 :=
  ⟨90, 2, 3, 13, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
example (h : goormaghtigh_repunit_values) (N : ℕ)
    (hN : HasTwoNontrivialRepunitRepresentations N) (h31 : N ≠ 31) : N = 8191 :=
  (h N hN).resolve_left h31

-- Two-digit repunits create extra values; both representations must have at least three digits.
example : repunit 3 3 = 13 ∧ repunit 12 2 = 13 := by decide
example (N : ℕ) (h : HasTwoNontrivialRepunitRepresentations N) :
    ∃ b d : ℕ, 2 ≤ b ∧ 3 ≤ d ∧ repunit b d = N := by
  rcases h with ⟨b₁, b₂, d₁, d₂, hb₁, hb₂, hne, hd₁, hd₂, hn₁, hn₂⟩
  exact ⟨b₂, d₂, hb₂, hd₂, hn₂⟩
