/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Decision
meta import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Decision

/-! A simple complete-matrix path can use a shortcut absent from the original graph. -/

namespace Cslib.Algorithms.Lean.TreeOrienteering.TestsDecision

open MetaMathlibExt.Complexity.NPComplete.Orienteering
private abbrev T := ((Tree.tip 0).graft 1 (.tip 1)).graft 2 (.tip 2)
private def p (x : ℕ) := if x = 2 then 9 else 0

private theorem bridge (c k : ℕ) : OrienteeringFeasible (instanceOf 3 T p 1 c k) ↔
    ∃ z, solve T p 1 c = some z ∧ k ≤ z.gain :=
  (decision_iff (by simp [Tree.Valid,Tree.verts]) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2

private def check : IO Unit := do
  let i := instanceOf 3 T p 1 5 9
  unless travelTime i 2 1 == 3 && (solve T p 1 5).map Trip.stops == some [2,0,1] do
    throw (IO.userError "matrix shortcut should expand through original root")
  unless (solve T p 1 4).map Trip.gain == some 0 do throw (IO.userError "tight bound")
#eval check

end Cslib.Algorithms.Lean.TreeOrienteering.TestsDecision
