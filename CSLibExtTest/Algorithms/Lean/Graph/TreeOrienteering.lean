/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering
meta import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering

/-! Return through the original root, reject unknown labels, and distinguish zero from no tour. -/

namespace Cslib.Algorithms.Lean.TreeOrienteering.TestsSolve

private abbrev T := ((((Tree.tip 0).graft 3 (.tip 1)).graft 2 (.tip 2)).graft 2 (.tip 3)).graft 3
  (.tip 4)
private def p : ℕ → ℕ | 2 | 3 => 4 | 4 => 7 | _ => 0
private def check : IO Unit := do
  let some z := solve T p 1 11 | throw (IO.userError "missing tour")
  unless z.gain == 8 && z.cost == 11 && z.stops == [3,0,2,0,1] do
    throw (IO.userError "two smaller branches beat the most valuable single branch")
  unless (solve T p 1 2).isNone && (solve T p 1 3).map Trip.gain == some 0 do
    throw (IO.userError "unreachable target versus zero prize")
  -- A request or endpoint outside the tree contributes no cut charge: zero is
  -- not a certificate that the missing label can be visited.
  unless (Tree.tip 0).need {7} 7 == 0 && (solve (.tip 0) p 7 0).isNone do
    throw (IO.userError "absent requested label has no realizable route")
  let free := (Tree.tip 0).graft 0 (.tip 1)
  unless (solve free (fun _ => 1) 0 0).map Trip.gain == some 2 do
    throw (IO.userError "free return does not duplicate root prize")
  unless (solve free p 3 99).isNone && (solve ((Tree.tip 0).graft 1 (.tip 0)) p 0 2).isNone do
    throw (IO.userError "invalid labels")
#eval check

end Cslib.Algorithms.Lean.TreeOrienteering.TestsSolve
