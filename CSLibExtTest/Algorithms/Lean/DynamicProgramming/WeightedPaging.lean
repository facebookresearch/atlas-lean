/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging
import Mathlib.Algebra.Order.Field.Rat
meta import Mathlib.Algebra.Order.Field.Rat

/-! Check zero-capacity semantics, malformed warm starts, and rational page prices. -/

namespace Cslib.Algorithms.Lean.WeightedPaging.TestsSolve
open Cslib.Algorithms.Lean.OfflineCaching

private def check : IO Unit := do
  let w := fun p : ℕ => if p=7 then (3/2:ℚ) else 0
  let requests := [7,11,7]
  unless solve 0 w [] requests == some (3,requests.map (fun p => .miss p none),[]) do
    throw (IO.userError "capacity zero stores nothing; repeats still miss")
  unless solve 2 w [7,11] [] == some (0,[],[7,11]) &&
      (solve 2 w [7,7] []).isNone && (solve 1 w [7,11] requests).isNone do
    throw (IO.userError "bad initial-cache validation")
  let some (v,ev,_) := solve 1 w [] [11,11,7] | throw (IO.userError "false rejection")
  unless v == 3/2 && ev == [.miss 11 none,.hit 11,.miss 7 (some 11)] do
    throw (IO.userError "zero-cost miss is not a hit")
#eval check

end Cslib.Algorithms.Lean.WeightedPaging.TestsSolve
