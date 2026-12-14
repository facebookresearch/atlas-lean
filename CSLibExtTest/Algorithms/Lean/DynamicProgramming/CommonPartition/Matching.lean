/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Matching
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Matching

/-! A full reordering must consume every block occurrence and the entire source text. -/

namespace Cslib.Algorithms.Lean.CommonPartition.TestsMatching

private def check : IO Unit := do
  let Q := [[0,1],[2],[0,1]]
  let some ids := matchOne [0,1,0,1,2] Q | throw (IO.userError "duplicate blocks rejected")
  unless ids.mergeSort==[0,1,2] && (matchOne [0,1,0,1,2,7] Q).isNone do
    throw (IO.userError "occurrence or whole-string mismatch")
#eval check

end Cslib.Algorithms.Lean.CommonPartition.TestsMatching
