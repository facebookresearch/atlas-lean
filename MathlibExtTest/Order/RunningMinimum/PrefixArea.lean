/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.RunningMinimum.PrefixArea
meta import MathlibExt.Order.RunningMinimum.PrefixArea
import Mathlib.Algebra.Order.Field.Rat

/-! The first strict price decrease, and the end of the profile, are different boundaries. -/

namespace RunningMinimum.Tests

private def check : IO Unit := do
  let r : List (ℚ × ℚ) := [(5,2),(5,1),(1,4)]
  unless horizon 5 r == 3 && area 5 r 2 == 10 && area 5 r 5 == 17 && area 5 r 10 == 19 do
    throw (IO.userError "wrong running-minimum prefix")
#eval check

end RunningMinimum.Tests
