/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ThreeStackBuildingNim

/-! Source: The examples in this file are verified here. -/

open MathlibExt.GameTheory.BuildingNim

namespace MathlibExtTest.GameTheory.ThreeStackBuildingNim

-- Exhaustive minimax on legal placements; only the zero-placement base uses the
-- imported Lean lemma.
-- In particular the tests below do not evaluate the classification of token counts.
@[instance_reducible] private def decideWin : (r a b c : ℕ) → Decidable (Wins r a b c)
  | 0, a, b, c => decidable_of_iff _ (wins_zero_iff a b c).symm
  | r + 1, a, b, c => by
    letI := decideWin r (a + 1) b c
    letI := decideWin r a (b + 1) c
    letI := decideWin r a b (c + 1)
    change Decidable (¬ Wins r (a + 1) b c ∨ ¬ Wins r a (b + 1) c ∨ ¬ Wins r a b (c + 1))
    infer_instance

attribute [local instance] decideWin

example : ¬ Wins 2 0 0 0 ∧ Wins 4 0 0 0 ∧ ¬ Wins 6 0 0 0 := by decide

-- Adding to the empty third stack at (3,2,0) hands the opponent the zero-xor triple (3,2,1).
example : Wins 1 3 2 0 ∧ ¬ Wins 0 3 2 1 ∧ Wins 0 3 2 0 := by decide

-- A larger exceptional start follows from the general theorem without enumerating plays.
example : ¬ Wins 62 0 0 0 := fun h =>
  (wins_three_iff 62 (by decide) ⟨31, rfl⟩).mp h 6 rfl

end MathlibExtTest.GameTheory.ThreeStackBuildingNim
