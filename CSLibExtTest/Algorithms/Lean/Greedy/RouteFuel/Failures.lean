/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Failures
meta import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Failures
import Mathlib.Algebra.Order.Field.Rat

/-! Report the earliest bad original row, and do not reject empty valid trips. -/

namespace Cslib.Algorithms.Lean.RouteFuel.TestsFailures

private def check : IO Unit := do
  let r : List (ℚ × ℚ) := [(1,2),(0,4),(-1,0)]
  unless fault 3 0 r == some (.leg 1) && fault 3 4 r == some .tank &&
      (fault (0:ℚ) 0 []).isNone && fault (2:ℚ) 0 [(1,-1)] == some (.leg 0) do
    throw (IO.userError "first bad row or tank")
#eval check

end Cslib.Algorithms.Lean.RouteFuel.TestsFailures
