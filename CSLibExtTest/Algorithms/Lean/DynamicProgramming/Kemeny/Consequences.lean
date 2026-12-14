/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Consequences
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Consequences

/-! All possible top candidates are returned; the pairwise lower bound can be strict. -/

namespace Cslib.Algorithms.Lean.Kemeny.TestsConsequences

private def checkResults : IO Unit := do
  let v := [[0,1,2],[1,2,0],[2,0,1]]
  unless winners 3 v == some {0,1,2} && winners 0 [] == some ∅ &&
      List.PairPenalty.floorCost (penalty v) [0,1,2] == 3 && check 3 v 4 [1,2,0] &&
      !check 3 v 3 [1,2,0] do throw (IO.userError "winners, majority gap or score certificate")
  -- A missing ballot entry does not affect this raw inversion count. Replay is not validation.
  unless check 1 [[]] 0 [0] && (solve 1 [[]]).isNone do
    throw (IO.userError "the election validator and the witness replay have different jobs")
#eval checkResults

end Cslib.Algorithms.Lean.Kemeny.TestsConsequences
