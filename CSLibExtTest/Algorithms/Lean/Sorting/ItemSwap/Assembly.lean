/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Assembly
meta import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Assembly

/-! A global helper may start in another moving cycle. -/

namespace Cslib.Algorithms.Lean.ItemSwap.TestsAssembly

private def check : IO Unit := do
  let w := [1,10,11,12,13,7]; let p := ([1,2,3,4] : List (Fin 6)).formPerm * Equiv.swap 0 5
  let s := script p (fun i => w[i.val]!) 0
  unless bill (fun i => w[i.val]!) s == 69 && replay p s == 1 && (roster p).length == 2 do
    throw (IO.userError "two-cycle reconstruction")
#eval check

end Cslib.Algorithms.Lean.ItemSwap.TestsAssembly
