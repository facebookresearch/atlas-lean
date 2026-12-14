/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing

/-! Setup savings can justify an early purchase, even in a zero-demand first period. -/

namespace Cslib.Algorithms.Lean.LotSizing.TestsLotSizing

private def check : IO Unit := do
  let ps : List (Period ℚ) := [⟨0,1,1,1⟩,⟨2,9,2,1⟩]
  unless solve ps == (5,[(2,2),(0,0)]) && solve ([] : List (Period ℚ)) == (0,[]) do
    throw (IO.userError "wrong optimal schedule")
#eval check

end Cslib.Algorithms.Lean.LotSizing.TestsLotSizing
