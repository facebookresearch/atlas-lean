/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Cuts
meta import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Cuts

/-! The spine edge is paid once, the branch edge twice, even for a request at its tip. -/

namespace Cslib.Algorithms.Lean.TreeOrienteering.TestsCuts

private abbrev T : Tree := ((Tree.tip 0).graft 3 (.tip 1)).graft 2 (.tip 2)
private def check : IO Unit := do
  unless T.need {0,1,2} 1 == 7 && T.need {2} 0 == 4 && T.need ∅ 1 == 3 do
    throw (IO.userError "wrong number of original crossings")
  unless T.distance 1 2 == 5 && T.via 0 [2] 1 == 7 do throw (IO.userError "metric closure")
#eval check

end Cslib.Algorithms.Lean.TreeOrienteering.TestsCuts
