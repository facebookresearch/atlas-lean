/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.EvenPalindromes

-- The binary alphabet fits the theorem; the words in question include the empty word.
example : ¬ Language.IsRegular {s | ∃ w : List Bool, s = w ++ w.reverse} :=
  Cslib.Language.not_isRegular_evenPalindromes Bool

example : ∃ w : List Bool, [] = w ++ w.reverse := ⟨[], rfl⟩

-- An odd palindrome is not of this doubled form.
example : ¬ ∃ w : List Bool, [true] = w ++ w.reverse := by
  rintro ⟨w, h⟩
  have hlen := congrArg List.length h
  simp at hlen
  omega
