/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Packing
meta import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Packing

/-! Packed obstructions are disjoint; overlap stops a third clause from being packed. -/

namespace Cslib.Algorithms.Lean.TournamentFeedback.TestsPacking

private def check : IO Unit := do
  let L := [[0,1,2],[2,3,4],[0,1,2],[6,7,8]]
  let P := packing L
  unless P.flatten.Nodup && P.length == 2 && L.all (fun b => b.any (P.flatten.contains ·)) do
    throw (IO.userError "not a disjoint maximal packing")
#eval check

end Cslib.Algorithms.Lean.TournamentFeedback.TestsPacking
