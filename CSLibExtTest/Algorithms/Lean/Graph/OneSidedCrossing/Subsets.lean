/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Subsets
meta import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Subsets

/-! A strict preference cycle cannot realize its independent pairwise lower bound. -/

namespace Cslib.Algorithms.Lean.OneSidedCrossing.TestsSubsets

private def c (a b : ℕ) := if (a+1)%3 = b then 7 else 2
private def check : IO Unit := do
  let (v,q) := minimumOrder c [2,0,1]
  unless q.mergeSort == [0,1,2] && v == 11 && value c q == v do
    throw (IO.userError "cyclic optimum")
  let part := subsetOrder c [2,0,1] {0,2}
  unless part == (2,[0,2]) do throw (IO.userError "subset calculation is not on original labels")
#eval check

end Cslib.Algorithms.Lean.OneSidedCrossing.TestsSubsets
