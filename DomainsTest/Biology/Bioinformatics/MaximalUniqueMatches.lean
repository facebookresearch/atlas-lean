/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.MaximalUniqueMatches

/-!
# Examples of maximal exact and unique matches

These examples distinguish the three MUMmer modes (Marçais et al., 2018),
including overlapping occurrences, boundary matches and a threshold greater than one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.MaximalUniqueMatches

open Domains.Biology.Bioinformatics.MaximalUniqueMatches

-- The reference is exhausted at each match; `00` occurs twice, overlapping, in the query.
example : IsMUM [0, 0] [0, 0, 0] 2 0 0 2 ∧ IsMUM [0, 0] [0, 0, 0] 2 0 1 2 ∧
    ¬ IsStrictMUM [0, 0] [0, 0, 0] 2 0 0 2 := by decide

-- Swapping the texts makes the repeated word a MEM but not a reference-unique MUM.
example : IsMEM [0, 0, 0] [0, 0] 2 0 0 2 ∧ ¬ IsMUM [0, 0, 0] [0, 0] 2 0 0 2 := by decide

-- The two aligned proper windows of `(1, 1, 2)` are extendible: `(1, 1, 1)` to the right
-- and `(2, 2, 1)` to the left.
example : IsStrictMUM [1, 0, 0, 1] [2, 0, 0, 2] 2 1 1 2 ∧
    ¬ IsMEM [1, 0, 0, 1] [2, 0, 0, 2] 1 1 1 1 ∧
    ¬ IsMEM [1, 0, 0, 1] [2, 0, 0, 2] 1 2 2 1 ∧
    ¬ IsMEM [1, 0, 0, 1] [2, 0, 0, 2] 3 1 1 2 := by decide

example : ¬ IsMEM ([] : List Bool) [] 1 0 0 0 := by decide

-- The query has three letters but there can be at most two strict MUMs.
example : {t : ℕ × ℕ × ℕ | IsStrictMUM [0, 1] [0, 2, 1] 1 t.1 t.2.1 t.2.2}.encard ≤ 2 :=
  encard_strictMums_le_min [0, 1] [0, 2, 1] 1

example : IsStrictMUM [0, 1] [0, 2, 1] 1 0 0 1 ∧ IsStrictMUM [0, 1] [0, 2, 1] 1 1 2 1 := by
  decide

-- Every pairing of the three reference copies with the four query copies survives threshold two.
example : 12 ≤ {t : ℕ × ℕ × ℕ | IsMEM (framedRepeats 1 [0, 0] 3) (framedRepeats 2 [0, 0] 4)
    2 t.1 t.2.1 t.2.2}.encard :=
  mul_le_encard_mems_framedRepeats (by decide : (1 : ℕ) ≠ 2) [0, 0] 2 (by decide) 3 4

end DomainsTest.Biology.Bioinformatics.MaximalUniqueMatches
