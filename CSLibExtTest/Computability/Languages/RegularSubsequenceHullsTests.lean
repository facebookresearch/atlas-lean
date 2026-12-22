/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.RegularSubsequenceHulls

/-! # Tests for the two scattered-subsequence hulls -/

namespace Cslib.Language

-- The middle letter can be skipped, but the two outside letters are not a factor.
example : [0, 2] ∈ subsequenceHull ({[0, 1, 2]} : Language Nat) :=
  ⟨_, rfl, by decide⟩

example : [0, 1, 2] ∈ supersequenceHull ({[0, 2]} : Language Nat) :=
  ⟨_, rfl, by decide⟩

example : ¬ List.IsInfix [0, 2] [0, 1, 2] := by decide

-- Neither operation can reverse the order of two distinct letters.
example : [2, 0] ∉ subsequenceHull ({[0, 1, 2]} : Language Nat) := by
  rintro ⟨_, rfl, h⟩
  exact (by decide : ¬ List.Sublist [2, 0] [0, 1, 2]) h

example : [0, 1, 2] ∉ supersequenceHull ({[2, 0]} : Language Nat) := by
  rintro ⟨_, rfl, h⟩
  exact (by decide : ¬ List.Sublist [2, 0] [0, 1, 2]) h

-- The empty language has no witnesses; the language {ε} does.
example {α : Type*} : subsequenceHull (0 : Language α) = 0 := by ext; simp

example {α : Type*} : supersequenceHull (0 : Language α) = 0 := by ext; simp

example {α : Type*} : subsequenceHull (1 : Language α) = 1 := by ext; simp

example {α : Type*} : supersequenceHull (1 : Language α) = ⊤ := by
  ext w
  exact iff_of_true ⟨[], rfl, List.nil_sublist w⟩ trivial

example : [] ∈ subsequenceHull ({[true]} : Language Bool) := ⟨_, rfl, by decide⟩

example {L : Language Bool} (hL : L.IsRegular) : (subsequenceHull L).IsRegular :=
  IsRegular.subsequenceHull hL

example {L : Language Nat} (hL : L.IsRegular) : (supersequenceHull L).IsRegular :=
  IsRegular.supersequenceHull hL

end Cslib.Language
