/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.MarkedReversalInequality

/-! # Separator, orientation, and unequal-length tests -/

open Cslib.Language

namespace CSLibExtTest.MarkedReversalInequality

local notation "O" => some false
local notation "I" => some true

private theorem on_fields (x y : List Bool) :
    x.map some ++ none :: y.reverse.map some ∈ markedReversalGrammar.language ↔ x ≠ y := by
  rw [markedReversalGrammar_language, mem_markedReversalInequality_iff]

-- With x = 01, the displayed suffix 10 encodes equality, while 01 encodes inequality.
example : [O, I, none, I, O] ∉ markedReversalGrammar.language :=
  fun h => (on_fields [false, true] [false, true]).mp h rfl

example : [O, I, none, O, I] ∈ markedReversalGrammar.language :=
  (on_fields [false, true] [true, false]).mpr (by decide)

-- Matching outer pairs can lead to an exhaustion mismatch, not just a bit mismatch.
example : [O, I, none, I, I, O] ∈ markedReversalGrammar.language :=
  (on_fields [false, true] [false, true, true]).mpr (by decide)

example : [I, O, none] ∈ markedReversalGrammar.language ∧
    [none, I] ∈ markedReversalGrammar.language :=
  ⟨(on_fields [true, false] []).mpr (by decide), (on_fields [] [true]).mpr (by decide)⟩

example : [none] ∉ markedReversalGrammar.language := fun h => (on_fields [] []).mp h rfl

example : [I, O] ∉ markedReversalGrammar.language := fun h =>
  (by decide : [I, O].count none ≠ 1) (markedReversalGrammar_count_separator h)

example : [none, I, none] ∉ markedReversalGrammar.language := fun h =>
  (by decide : [none, I, none].count none ≠ 1) (markedReversalGrammar_count_separator h)

example : markedReversalInequality.IsContextFree ∧ ¬ markedReversalInequality.IsRegular :=
  ⟨⟨_, markedReversalGrammar_language⟩, markedReversalInequality_not_isRegular⟩

end CSLibExtTest.MarkedReversalInequality
