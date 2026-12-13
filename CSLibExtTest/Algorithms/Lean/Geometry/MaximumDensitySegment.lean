/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment
meta import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment
import CSLibExt.Algorithms.Lean.DynamicProgramming.MaximumSubarray
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MaximumSubarray

/-! The greatest sum and greatest density can choose different segments on the same profits. -/

namespace Cslib.Algorithms.Lean.MaximumDensitySegment.TestsSolve

private def check : IO Unit := do
  let xs : List (ℚ × ℚ) := [(9,9),(4,1)]
  unless solve xs 1 10 == some (1,2,4) &&
      (Cslib.Algorithms.Lean.TimeM.maxSubarraySum (xs.map Prod.fst)).ret == some 13 do
    throw (IO.userError "ratio is not Kadane's sum")
  unless solve [(2,1),(0,1),(10,1)] 2 2 == some (1,3,5) do throw (IO.userError "fixed width")
  unless solve [(-7,2),(-3,1)] 2 3 == some (0,2,-10/3) do throw (IO.userError "negative optimum")
  unless (solve xs 2 8).isNone && (solve xs 4 2).isNone && (solve [] 0 0).isNone &&
      (solve [(1,0)] 0 1).isNone && (solve [(1,-1)] (-2) 1).isNone do
    throw (IO.userError "infeasible width window or invalid input width")
#eval check

end Cslib.Algorithms.Lean.MaximumDensitySegment.TestsSolve
