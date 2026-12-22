/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.CycleInventoryTransport.Moves
meta import CSLibExt.Algorithms.Lean.Graph.CycleInventoryTransport.Moves
import Mathlib.Data.Fin.VecNotation

/-! The prescribed flow may require a deposit before the next source can spend. -/

namespace Cslib.Algorithms.Lean.CycleInventoryTransport.MovesTests

private def a : Fin 4 → ℕ := ![1,0,0,0]
private def b : Fin 4 → ℕ := ![0,0,1,0]
private def f : Fin 4 → ℤ := ![0,1,1,0]

example : Balanced a b f := by unfold Balanced; decide

private def check : IO Unit := do
  unless (replay a [(2,true),(1,true)]).isNone do throw (IO.userError "cannot borrow at site one")
  let ms := realize a f
  unless ms == [(1,true),(2,true)] && (replay a ms).map (fun c => (List.finRange 4).map c) ==
      some [0,0,1,0] do throw (IO.userError "funded order must deliver the unit")
  unless source ((0,true) : Move 1) == 3 && destination ((0,true) : Move 1) == 0 do
    throw (IO.userError "edge zero wraps back to the first site")

#eval check

end Cslib.Algorithms.Lean.CycleInventoryTransport.MovesTests
