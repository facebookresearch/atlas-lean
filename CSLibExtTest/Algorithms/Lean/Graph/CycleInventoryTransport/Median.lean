/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.CycleInventoryTransport.Median
meta import CSLibExt.Algorithms.Lean.Graph.CycleInventoryTransport.Median
import Mathlib.Data.Fin.VecNotation

/-! A heavy observation can change the median; zero weights and ties have defined behavior. -/

namespace Cslib.Algorithms.Lean.CycleInventoryTransport.MedianTests

private def p : Fin 4 → ℤ := ![-5,-1,2,7]

private def check : IO Unit := do
  unless median p ![1,1,1,5] == 7 && median p (fun _ => 1) == -1 do
    throw (IO.userError "weighted majority and lower endpoint of a median interval")
  unless median p (fun _ => 0) == -5 do throw (IO.userError "choose an observed zero-weight median")
  unless charge (fun _ => 1) (fun i => p i + 1) == charge (fun _ => 1) (fun i => p i - 2) do
    throw (IO.userError "both endpoints of the unweighted middle interval attain the same cost")

#eval check

end Cslib.Algorithms.Lean.CycleInventoryTransport.MedianTests
