/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.RouteFuel
meta import CSLibExt.Algorithms.Lean.Greedy.RouteFuel
import Mathlib.Algebra.Order.Field.Rat

/-! More buying stops can cost less; arriving above the target causes no sale. -/

namespace Cslib.Algorithms.Lean.RouteFuel.TestsRouteFuel

private def check : IO Unit := do
  let r : List (ℚ × ℚ) := [(5,1),(1,1)]
  unless solve 2 0 r == some (6,[1,1]) && replay 2 0 r [2,0] == some (0,10) &&
      solve 4 3 r == some (0,[0,0]) do throw (IO.userError "money versus stops or excess stock")
#eval check

end Cslib.Algorithms.Lean.RouteFuel.TestsRouteFuel
