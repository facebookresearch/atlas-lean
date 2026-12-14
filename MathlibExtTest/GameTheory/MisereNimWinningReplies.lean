/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MisereNimWinningReplies

/-! Source: The examples in this file are verified here. -/

open MetaMathlibExt.BoutonNim.Misere

namespace MathlibExtTest.GameTheory.MisereNimWinningReplies

-- No move wins under this convention; a forced last move loses.
example : ¬ Losing [] ∧ ¬ Losing [0, 0] ∧ Losing [0, 1, 0] := by
  simp [losing_iff, Nat.odd_iff]

-- A legal winning reply in the unit-only regime.
example : Move [1, 0, 1] [0, 0, 1] ∧ Losing [0, 0, 1] :=
  unit_reply [] [0, 1] (by decide) (by decide)

-- When the other heaps include an even number of ones, keep one counter; when odd, clear it.
example : Move [1, 4, 1] [1, 1, 1] ∧ Losing [1, 1, 1] :=
  last_large_reply [1] [1] 4 (by decide) (by decide)

example : Move [4, 1] [0, 1] ∧ Losing [0, 1] :=
  last_large_reply [] [1] 4 (by decide) (by decide)

-- With two large heaps, the xor reply takes 5 to 3; the opponent then faces xor zero.
example : Move [5, 3] [3, 3] ∧ Losing [3, 3] := by
  refine ⟨⟨[], [3], 5, 3, by decide, rfl, rfl⟩, (losing_iff _).mpr ?_⟩
  decide

end MathlibExtTest.GameTheory.MisereNimWinningReplies
