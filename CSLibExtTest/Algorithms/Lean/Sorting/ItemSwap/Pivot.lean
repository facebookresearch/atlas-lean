/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Pivot
meta import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Pivot

/-! When both minima have the same weight there is no strict gain from borrowing. -/

namespace Cslib.Algorithms.Lean.ItemSwap.TestsPivot

private def check : IO Unit := do
  let w (i : ℕ) := if i<2 then 0 else 10
  unless chooseCycle w 0 1 [2,3,4] == star 1 [2,3,4] do throw (IO.userError "tied pivots")
  unless (chooseCycle w 0 1 []).isEmpty do throw (IO.userError "singleton")
#eval check

end Cslib.Algorithms.Lean.ItemSwap.TestsPivot
