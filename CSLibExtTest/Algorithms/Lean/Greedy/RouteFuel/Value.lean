/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Value
meta import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Value
import Mathlib.Algebra.Order.Field.Rat

/-! If a cheaper station lies beyond the tank range, the target is capped at capacity. -/

namespace Cslib.Algorithms.Lean.RouteFuel.TestsValue

private def check : IO Unit := do
  unless target (4:ℚ) 3 2 [(5,4),(1,1)] == 4 && target (8:ℚ) 3 2 [(5,4),(1,1)] == 6 &&
      target (8:ℚ) 3 2 [] == 2 do throw (IO.userError "tank, cheaper station, or destination")
  -- A low ceiling can underprice the credit for free starting stock. Here no purchase
  -- is needed; the unchecked formula gives 5 at ceiling 0, and the correct 0 at ceiling 5.
  let r : List (ℚ × ℚ) := [(5,1)]
  unless value 0 1 r 1 == 5 && value 5 1 r 1 == 0 do
    throw (IO.userError "initial stock credit needs an upper price bound")
#eval check

end Cslib.Algorithms.Lean.RouteFuel.TestsValue
