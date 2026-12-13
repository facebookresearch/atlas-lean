/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Intervals
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Intervals

/-! Interval starts and singleton costs are in original coordinates, even far from index zero. -/

namespace Cslib.Algorithms.Lean.MinimaxSearch.TestsIntervals

private def check : IO Unit := do
  let key (i : ℕ) := 5*i + 7
  let D := rows id key 5 6
  unless D.map Array.size == #[6,5,4,3,2,1] do throw (IO.userError "nontriangular table")
  let z := entry D 2 2
  unless z.1 == 39 && BinarySearchTree.inorder z.2 == [17,22] do
    throw (IO.userError "subproblem lost original tolls")
  unless (entry D 0 5).1 == 0 && (entry D 1 4).1 == 27 do throw (IO.userError "boundary rows")
#eval check

end Cslib.Algorithms.Lean.MinimaxSearch.TestsIntervals
