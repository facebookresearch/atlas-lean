/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.FixedPatternRunSubwords

open Cslib.Language.BinaryRuns List

example : spell false [2, 1, 3] <+ spell false [2, 4, 5] := by decide
example : ¬(spell true [3, 1, 2] <+ spell true [2, 4, 4]) := by decide
example : spell false [] = [] := rfl

-- A word can contain the anchor but still have the wrong pattern.
example : [true, false, true] ∉ rayProduct true [1] := by
  rw [← pattern_upward_eq]
  rintro ⟨⟨qs, hl, eq⟩, _⟩
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hl.symm
  have mem : false ∈ spell true [p] := eq ▸ (by decide : false ∈ [true, false, true])
  simp [spell] at mem
