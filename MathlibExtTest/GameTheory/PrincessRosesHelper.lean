/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelper

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- The gap between the two smallest piles can be positive even for an empty helper board.
example (n : ℕ) : Equiv (princessRoses ![n, n, n, 0]) (princessRosesHelper (0, 0, 0)) := by
  simpa using princessRoses_equiv_princessRosesHelper n n n 0 le_rfl le_rfl (Nat.zero_le _)

-- Equal upper helper coordinates forbid the move lowering the last coordinate alone.
-- Lowering the smallest pile alone can still change all three coordinates.
example : (1, 2, 2) ∈ princessRosesHelperMoves (2, 3, 3) ∧
    (2, 3, 2) ∉ princessRosesHelperMoves (2, 3, 3) := by
  decide

-- With enough separation all seven moves are legal, including the two size-two decrements.
example : princessRosesHelperMoves (2, 4, 6) =
    {(1, 3, 5), (1, 4, 6), (1, 2, 5), (1, 3, 4), (2, 3, 6), (2, 3, 5), (2, 4, 5)} := by
  decide
