/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.ListInput
meta import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.ListInput

/-! On a raw value list the reported bill sorts values, charging original IDs. -/

namespace Cslib.Algorithms.Lean.ItemSwap.TestsListInput

private def check : IO Unit := do
  let a := [1,5,3,4,2]; let b := [4,3,2,1]
  unless (sortValues a).1 == 7 && (sortValues b).1 == 10 do throw (IO.userError "raw input")
  unless values b (replay 1 (sortValues b).2) == [1,2,3,4] do throw (IO.userError "slot reading")
  unless (sortValues []).2.isEmpty && (sortValues [7]).1 == 0 do throw (IO.userError "fixed input")
#eval check

end Cslib.Algorithms.Lean.ItemSwap.TestsListInput
