/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LevelRookLevelCounts

open MetaMathlibExt

-- An unsorted board mixes complete columns and a remainder in its first level.
example : (((ferrersBoardCells [5, 1, 7]).filter fun q => q.2 / 3 = 0).card : ℤ) = 7 := by
  decide

-- The same board has five cells in the next level and one at its top boundary.
example : (((ferrersBoardCells [5, 1, 7]).filter fun q => q.2 / 3 = 1).card : ℤ) = 5 := by
  decide

example : (((ferrersBoardCells [5, 1, 7]).filter fun q => q.2 / 3 = 2).card : ℤ) = 1 := by
  decide

-- Zero-height columns and exact multiples have no spurious boundary-level cells.
example : (((ferrersBoardCells [0, 6, 2]).filter fun q => q.2 / 3 = 2).card : ℤ) = 0 := by
  decide

example (m : ℕ) (hm : 0 < m) (l : ℕ) :
    (((ferrersBoardCells []).filter fun q => q.2 / m = l).card : ℤ) =
      (m : ℤ) * ((0 - ferrersPrefixCount 0 (fun _ => 0) l : ℕ) : ℤ) +
        levelRookZoneRemainder m [] l := by
  simpa using levelRookLevel_card_eq m hm [] l

#print axioms levelRookLevel_card_eq
