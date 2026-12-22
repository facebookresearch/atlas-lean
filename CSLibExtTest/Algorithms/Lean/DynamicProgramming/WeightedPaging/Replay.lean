/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Replay
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Replay

/-! Reject forged victim or hit claims rather than silently adjusting the witness. -/

namespace Cslib.Algorithms.Lean.WeightedPaging.TestsReplay
open Cslib.Algorithms.Lean.OfflineCaching

private def check : IO Unit := do
  let c := [3,7]
  unless replay 2 c [.miss 5 (some 3),.hit 7] == some [[5,7],[5,7]] do
    throw (IO.userError "wrong snapshot")
  unless (replay 2 c [.hit 5]).isNone && (replay 2 c [.miss 7 (some 3)]).isNone &&
      (replay 2 c [.miss 5 none]).isNone && (replay 2 c [.miss 5 (some 8)]).isNone do
    throw (IO.userError "forged certificate accepted")
#eval check

end Cslib.Algorithms.Lean.WeightedPaging.TestsReplay
