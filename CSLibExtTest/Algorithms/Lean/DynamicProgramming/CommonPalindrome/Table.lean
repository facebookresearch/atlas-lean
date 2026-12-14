/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Table
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Table

/-! A strict interior excludes both outer occurrences while retaining its center. -/

namespace Cslib.Algorithms.Lean.CommonPalindrome.TestsTable

private def check : IO Unit := do
  let x : List ℕ := [0,1,0]; let ps := matchGrid x x; let ss := shells x ps
  let bounds : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) := ((0,0),(2,2))
  unless (table ps ss 2).isEmpty && (table ps ss 3).length == 1 &&
      query x x (some bounds) == [(1,1)] do throw (IO.userError "strict interior or width order")
  -- A caller-supplied shell list can repeat keys and need not come from the supplied grid.
  let duplicateTable := table ([] : List (Pos 3 3)) [bounds,bounds] 3
  unless duplicateTable.length == 2 do throw (IO.userError "raw shell records are not deduplicated")
#eval check

end Cslib.Algorithms.Lean.CommonPalindrome.TestsTable
