/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.MarkedTallies

/-! # Marked-tally grammar tests -/

open Cslib.Language

namespace CSLibExtTest.MarkedTallies

local notation "O" => some false
local notation "I" => some true

example : [none] ∈ (markedTallyGrammar false).language := by
  rw [markedTallyGrammar_unary_language]
  exact ⟨[], rfl⟩

example : [none] ∈ (markedTallyGrammar true).language := by
  rw [markedTallyGrammar_cross_language]
  exact ⟨[], [], rfl, rfl⟩

example : [O, I, O, I, none, O, O] ∈ (markedTallyGrammar false).language := by
  rw [markedTallyGrammar_unary_language]
  exact ⟨[false, true, false, true], rfl⟩

example : [O, O, I, none, I, O, I, O] ∈ (markedTallyGrammar true).language := by
  rw [markedTallyGrammar_cross_language]
  exact ⟨[false, false, true], [true, false, true, false], rfl, rfl⟩

example : [I, I, none] ∈ (markedTallyGrammar false).language := by
  rw [markedTallyGrammar_unary_language]
  exact ⟨[true, true], rfl⟩

-- The freely generated trailing zeros in the cross-count grammar are not unary tally digits.
example : [none, O] ∈ (markedTallyGrammar true).language ∧
    [none, O] ∉ (markedTallyGrammar false).language := by
  rw [markedTallyGrammar_cross_language, markedTallyGrammar_unary_language]
  refine ⟨⟨[], [false], rfl, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  cases x <;> simp at hx

-- Here the input has no zeros but the output has a one.
example : [none, I] ∉ (markedTallyGrammar true).language := by
  rw [markedTallyGrammar_cross_language]
  rintro ⟨x, y, h, he⟩
  cases x with
  | cons a x => simp at he
  | nil =>
    cases y with
    | nil => simp at he
    | cons b y =>
      cases b <;> simp_all

-- Missing and repeated markers are rejected in both settings.
example (b : Bool) : [] ∉ (markedTallyGrammar b).language := fun h =>
  (by decide : ([] : List (Option Bool)).count none ≠ 1) (markedTallyGrammar_count_separator h)

example (b : Bool) : [none, O, none] ∉ (markedTallyGrammar b).language := fun h =>
  (by decide : [none, O, none].count none ≠ 1) (markedTallyGrammar_count_separator h)

end CSLibExtTest.MarkedTallies
