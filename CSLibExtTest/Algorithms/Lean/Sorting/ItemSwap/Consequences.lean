/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Consequences
meta import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Consequences

/-! A five-move borrowed solution can cost less than a three-move internal star. -/

namespace Cslib.Algorithms.Lean.ItemSwap.TestsConsequences

private def check : IO Unit := do
  let p := ([1,2,3,4] : List (Fin 5)).formPerm; let w := [1,10,11,12,13]
  let (v,s) := solve (fun i => w[i.val]!) p 1
  unless v==61 && s.length==5 && replay p s == 1 do throw (IO.userError "borrowed optimum")
  unless (solve (fun _ => 1) p 1).2.length==3 do throw (IO.userError "unit optimum")
#eval check

end Cslib.Algorithms.Lean.ItemSwap.TestsConsequences
