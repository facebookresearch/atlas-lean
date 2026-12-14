/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Table
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Table

/-! Matching a prefix may use a nonadjacent set of target block occurrences. -/

namespace Cslib.Algorithms.Lean.CommonPartition.TestsTable

private def check : IO Unit := do
  let Q := [[2],[5],[2]]; let U := Finset.range 3
  let row := layer [2,2,5] Q U 2
  let some (some ord) := row.lookup {0,2} | throw (IO.userError "missing labeled prefix")
  unless ord.mergeSort == [0,2] && (pieces Q ord).flatten == [2,2] do
    throw (IO.userError "wrong occurrences")
#eval check

end Cslib.Algorithms.Lean.CommonPartition.TestsTable
