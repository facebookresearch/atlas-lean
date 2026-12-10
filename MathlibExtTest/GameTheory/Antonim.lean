/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Antonim

open MathlibExt.GameTheory.Antonim MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.Antonim

-- The largest heap can pass the size 5 to reach 3. Equal positive sizes, a second zero,
-- changing two labels and removing an empty heap are not legal prefix reductions.
example : [5, 0, 3] ∈ lowerPrefixes [5, 0, 9] ∧ [5, 0, 5] ∉ lowerPrefixes [5, 0, 9] ∧
    [5, 0, 0] ∉ lowerPrefixes [5, 0, 9] ∧ [4, 0, 8] ∉ lowerPrefixes [5, 0, 9] ∧
    [5, 9] ∉ lowerPrefixes [5, 0, 9] := by decide

-- Five heaps occupying every size below 5 are immobile, though many chips remain.
private def packed : Board := ⟨([2, 4, 1, 3], 0), by decide⟩
example : moves packed = ∅ := by decide

-- The formal state type excludes an all-zero tuple with more than one heap.
example : ¬ LosingCompletion [0] 0 := fun ⟨h, _⟩ => h.2 (by simp)
example : LosingCompletion [] 0 := (losing_completion_mex [] (by decide)).2.2 0 |>.2 (by decide)

-- Both kinds of exclusions matter: the prefix already occupies 0,2,3,5, and legal lower
-- prefixes contribute 1,4,6,7. In particular, picking the first unused size alone fails.
example : (lowerPrefixes [0, 3, 2, 5]).image completion = {1, 4, 6, 7} := by decide
example : LosingCompletion [0, 3, 2, 5] 8 ∧ ¬ LosingCompletion [0, 3, 2, 5] 1 := by
  have h := (losing_completion_mex [0, 3, 2, 5] (by decide)).2.2
  exact ⟨(h _).2 (by decide), fun hbad => (by decide : 1 ≠ completion [0, 3, 2, 5]) ((h _).1 hbad)⟩

#print axioms MathlibExt.GameTheory.Antonim.losing_completion_mex

end MathlibExtTest.GameTheory.Antonim
