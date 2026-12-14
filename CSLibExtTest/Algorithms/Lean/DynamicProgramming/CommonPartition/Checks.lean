/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Checks
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Checks

/-! Reject double-use of a target occurrence even when its spelling matches exactly. -/

namespace Cslib.Algorithms.Lean.CommonPartition.TestsChecks

private def check : IO Unit := do
  let good : Witness := ⟨[[7],[7]],[1,0]⟩; let bad : Witness := ⟨[[7],[7]],[0,0]⟩
  unless verify [7,7] [7,7] 2 good && !verify [7,7] [7,7] 2 bad &&
      !verify [7,7] [7,7] 1 good do throw (IO.userError "bad certificate")
  unless imbalance [0,1,0] [0,1,1] == some (0,2,1) do throw (IO.userError "missing obstruction")
#eval check

end Cslib.Algorithms.Lean.CommonPartition.TestsChecks
