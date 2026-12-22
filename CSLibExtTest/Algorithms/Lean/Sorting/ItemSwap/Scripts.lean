/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Scripts
meta import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Scripts

/-! Borrowing restores the helper; original item IDs, not slot numbers, pay for each move. -/

namespace Cslib.Algorithms.Lean.ItemSwap.TestsScripts

private def check : IO Unit := do
  let s := borrow 0 1 ([2,3,4] : List ℕ)
  unless s == [(0,1),(0,4),(0,3),(0,2),(0,1)] do throw (IO.userError "helper itinerary")
  let p := ([1,2,3,4] : List ℕ).formPerm
  unless (List.range 6).all (fun x => replay p s x == x) do throw (IO.userError "replay")
#eval check

end Cslib.Algorithms.Lean.ItemSwap.TestsScripts
