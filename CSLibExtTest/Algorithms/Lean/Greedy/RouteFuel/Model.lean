/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Model
meta import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Model
import Mathlib.Algebra.Order.Field.Rat

/-! Replay checks both capacity and length and returns the actual residual fuel. -/

namespace Cslib.Algorithms.Lean.RouteFuel.TestsModel

private def check : IO Unit := do
  let r : List (ℚ × ℚ) := [(2,1),(3,1)]
  unless replay 3 1 r [2,0] == some (1,4) && (replay 3 1 r [3,0]).isNone &&
      (replay 3 1 r [0]).isNone && (replay 3 1 r [0,-1]).isNone do throw (IO.userError "tank")
#eval check

end Cslib.Algorithms.Lean.RouteFuel.TestsModel
