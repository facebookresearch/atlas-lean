/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Furthest
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Furthest

/-! A cold cache exhibits a strict miss-count versus fetching-cost difference too. -/

namespace Cslib.Algorithms.Lean.WeightedPaging.TestsFurthest
open Cslib.Algorithms.Lean.OfflineCaching

private def check : IO Unit := do
  let w := fun p : ℕ => if p=0 then 10 else 1; let xs := [0,1,2,1,2,0]
  let some (v,es,_) := solve 2 w [] xs | throw (IO.userError "false rejection")
  let greedy := (furthestInFuture 2 xs []).1
  unless v == 14 && bill w greedy == 22 && misses es == 5 && misses greedy == 4 do
    throw (IO.userError "weighted versus unit optimum")
#eval check

end Cslib.Algorithms.Lean.WeightedPaging.TestsFurthest
