/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Table
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Table

/-! Only one winner row per subset is needed for the ordinary score optimization. -/

namespace Cslib.Algorithms.Lean.Kemeny.TestsTable

private def checkTable : IO Unit := do
  let p := fun x y : Nat => if x>y then 1 else 0
  let U := Finset.range 4; let tab := table p U 4
  unless (keys U 2).length == 6 && readRow tab {1,3} == (0,[1,3]) &&
      readRow tab U == (0,[0,1,2,3]) do throw (IO.userError "subset table")
#eval checkTable

end Cslib.Algorithms.Lean.Kemeny.TestsTable
