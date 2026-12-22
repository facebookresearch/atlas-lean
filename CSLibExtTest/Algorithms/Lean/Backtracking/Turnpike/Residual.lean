/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Residual
meta import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Residual

/-! Equal numerical gaps may occur in both the placed and outstanding pairs. -/

namespace Int.Turnpike.TestsResidual
open MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

private def check : IO Unit := do
  let P : Finset ℤ := {0,2,4,6}; let S : Finset ℤ := {0,2,6}
  unless pending P S == ([2,2,4] : List ℕ) && distances S == ([2,4,6] : List ℕ) do
    throw (IO.userError "lost a repeated gap by subtracting supports")
#eval check

end Int.Turnpike.TestsResidual
