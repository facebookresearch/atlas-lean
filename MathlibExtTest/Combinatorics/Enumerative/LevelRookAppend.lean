/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LevelRookAppend

open MetaMathlibExt

-- Every cell of the new column is in the occupied level when the old rook
-- lies in [1]; there are no two-rook placements.
example : (∑ _F ∈ levelRookPlacements 2 ([1] ++ [2]), (1 : ℤ)) = 4 := by decide

-- The top row of height3 is in a new level and permits two placements of
-- two rooks together with the two choices in the old column.
example : (∑ _F ∈ levelRookPlacements 2 ([2] ++ [3]), (1 : ℤ)) = 8 := by decide

example (m h : ℕ) (v : Finset (ℕ × ℕ) → ℤ) :
    ∑ G ∈ levelRookPlacements m ([] ++ [h]), v G =
      ∑ F ∈ levelRookPlacements m [],
        (v F + ∑ r ∈ (Finset.range h).filter (fun r => r / m ∉ F.image (fun c => c.2 / m)),
          v (insert (0, r) F)) := sum_levelRookPlacements_append m [] h v

#print axioms sum_levelRookPlacements_append
