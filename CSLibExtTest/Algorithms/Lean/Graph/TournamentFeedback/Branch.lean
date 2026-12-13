/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Branch
meta import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Branch

/-! On overlapping obstructions the first branch can fail even though a later branch fits. -/

namespace Cslib.Algorithms.Lean.TournamentFeedback.TestsBranch

private def check : IO Unit := do
  let L := [[0,1,3],[0,3,4],[1,2,3]]
  unless (bounded 0 L).isNone && bounded 1 L == some {3} do throw (IO.userError "branch or budget")
  unless minimumUpTo L 4 == some {3} do throw (IO.userError "nonminimal result at a loose budget")
  unless bounded 0 ([] : List (List ℕ)) == some ∅ && (bounded 3 [[]] : Option (Finset ℕ)).isNone do
    throw (IO.userError "empty family versus empty obstruction")
#eval check

end Cslib.Algorithms.Lean.TournamentFeedback.TestsBranch
