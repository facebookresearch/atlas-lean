/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.NColorCompositionAllowedTernary

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

example : Nonempty (ColorCompAllowed 1 1 ≃ TernaryAdmissible 1 1) :=
  nonempty_equiv_colorCompAllowed_ternary 1 1 (by decide) (by decide)

example : ColorCompAllowed 1 1 := ⟨[(1, 1)], by decide⟩

example : TernaryAdmissible 1 1 := ⟨[], by decide⟩

-- Leading, trailing, and adjacent zeros give three distinct empty segments.
example : splitZeros [0, 1, 0, 0, 2, 0] = [[], [1], [], [2], []] := by decide

example : TernaryAdmissible 1 7 := ⟨[0, 1, 0, 0, 2, 0], by decide⟩

-- The two colors have different shortest runs. These attain both bounds at b = 2.
example : TernaryAdmissible 2 5 := ⟨[1, 0, 2, 2], by decide⟩

-- Figure 4: split the word into parts by counting joins and reading their color.
example :
    (splitZeros [2, 2, 2, 2, 0, 1, 1, 0, 2, 2, 2, 0, 1, 1, 1]).map
      (fun s => (s.length + 1, if s.head? = some 2 then 4 else 3)) =
        [(5, 4), (3, 3), (4, 4), (4, 3)] := by decide

-- The printed zero-separation condition alone would not rule out this word.
example : ¬ ∃ t : TernaryAdmissible 3 2, t.val = [0] := by
  rintro ⟨⟨_, h⟩, rfl⟩
  revert h
  decide

example : ¬ ∃ t : TernaryAdmissible 3 2, t.val = [1] := by
  rintro ⟨⟨_, h⟩, rfl⟩
  revert h
  decide

example : ¬ ∃ t : TernaryAdmissible 2 2, t.val = [2] := by
  rintro ⟨⟨_, h⟩, rfl⟩
  revert h
  decide

example : ¬ ∃ t : TernaryAdmissible 1 3, t.val = [1, 2] := by
  rintro ⟨⟨_, h⟩, rfl⟩
  revert h
  decide
