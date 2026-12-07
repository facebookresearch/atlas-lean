/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.CNF.RelativizedPigeonhole

namespace Cslib.Logic.LegacyPL.RelativizedPigeonhole

-- Equal coordinates in different families need not denote the same variable.
example : pVar 1 0 ≠ rVar 1 ∧ qVar 1 0 ≠ pVar 1 0 ∧ pairVar 1 0 ≠ zVar 1 0 :=
  by decide +kernel

-- Pin the literal signs and coordinates of every wide family, not only the clause count.
example : wide 2 2 =
    [[(pVar 0 0, true), (pVar 0 1, true)],
      [(pVar 1 0, true), (pVar 1 1, true)],
      [(pVar 0 0, false), (pVar 1 0, false)],
      [(pVar 0 1, false), (pVar 1 1, false)],
      [(pVar 1 0, false), (pVar 0 0, false)],
      [(pVar 1 1, false), (pVar 0 1, false)],
      [(pVar 0 0, false), (rVar 0, true)],
      [(pVar 0 1, false), (rVar 1, true)],
      [(pVar 1 0, false), (rVar 0, true)],
      [(pVar 1 1, false), (rVar 1, true)],
      [(rVar 0, false), (qVar 0 0, true)],
      [(rVar 1, false), (qVar 1 0, true)],
      [(rVar 0, false), (rVar 1, false), (qVar 0 0, false), (qVar 1 0, false)],
      [(rVar 1, false), (rVar 0, false), (qVar 1 0, false), (qVar 0 0, false)]] :=
  by decide +kernel

example : (wide 2 2).length = 14 := by decide +kernel
example : (narrow 2 2).length = 16 := by decide +kernel
example : (narrow 4 4).length = 128 := by decide +kernel
example : (wide 4 4).vars.card = 32 := by decide +kernel
example : (narrow 4 4).vars.card = 52 := by decide +kernel
example : (narrow 5 6).length = 338 := by decide +kernel
example : (narrow 5 6).vars.card = 117 := by decide +kernel

-- The short choices are not rewritten merely to introduce auxiliaries.
example : narrowPlacements 3 3 = placements 3 3 := by decide +kernel
example : narrowHoles 3 3 = holes 3 3 := by decide +kernel

-- For five literals the two-literal endpoints surround one single-literal middle clause.
example : splitClause (fun i => 50 + i)
    [(0, true), (1, false), (2, true), (3, false), (4, true)] =
    [[(0, true), (1, false), (50, true)],
      [(50, false), (2, true), (51, true)], [(51, false), (3, false), (4, true)]] :=
  by decide +kernel

-- A second middle clause must advance the same chain instead of resetting its auxiliary.
example : splitClause (fun i => 60 + i)
    [(0, true), (1, false), (2, true), (3, false), (4, true), (5, false)] =
    [[(0, true), (1, false), (60, true)], [(60, false), (2, true), (61, true)],
      [(61, false), (3, false), (62, true)], [(62, false), (4, true), (5, false)]] :=
  by decide +kernel

-- One shared marker for an ordered pair guards all holes, not just one hole.
example : [(rVar 0, false), (rVar 1, false), (pairVar 0 1, true)] ∈ markPairs 3 :=
  by decide +kernel
example : [(pairVar 0 1, false), (qVar 0 0, false), (qVar 1 0, false)] ∈
    narrowSeparateQ 3 3 := by decide +kernel
example : [(pairVar 0 1, false), (qVar 0 1, false), (qVar 1 1, false)] ∈
    narrowSeparateQ 3 3 := by decide +kernel

example : ((narrow 4 4).all (fun c => decide (c.length ≤ 3))) = true := by decide +kernel

end Cslib.Logic.LegacyPL.RelativizedPigeonhole
