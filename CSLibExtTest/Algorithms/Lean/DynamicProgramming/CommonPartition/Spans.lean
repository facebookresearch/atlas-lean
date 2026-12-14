/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Spans
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Spans

/-! Occurrence permutation maps identical words to different target positions. -/

namespace Cslib.Algorithms.Lean.CommonPartition.TestsSpans

private def check : IO Unit := do
  let w : Witness := ⟨[[4,1],[2],[4,1]],[2,0,1]⟩
  unless spans w == [(0,3,2),(2,0,2),(4,2,1)] do throw (IO.userError "reused equal block")
  -- A raw Witness is just data. It can reuse a real block or ask for a nonexistent one.
  let repeated : Witness := ⟨[[7]],[0,0]⟩; let missing : Witness := ⟨[[7]],[1]⟩
  unless spans repeated == [(0,0,1),(1,0,1)] && spans missing == [(0,1,0)] do
    throw (IO.userError "raw spans are not a validator")
#eval check

end Cslib.Algorithms.Lean.CommonPartition.TestsSpans
