/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition

/-! Reordering contiguous blocks is not a sequence of reversal or transposition operations. -/

namespace Cslib.Algorithms.Lean.CommonPartition.TestsCommonPartition

private def check : IO Unit := do
  unless (solve [0,1,2,3] [2,3,0,1]).map Prod.fst==some 2 &&
      (solve [0,1,2,3] [3,2,1,0]).map Prod.fst==some 4 do throw (IO.userError "wrong objective")
  unless (solve [] []).map Prod.fst==some 0 && (solve [5] []).isNone do
    throw (IO.userError "empty instance")
#eval check

end Cslib.Algorithms.Lean.CommonPartition.TestsCommonPartition
