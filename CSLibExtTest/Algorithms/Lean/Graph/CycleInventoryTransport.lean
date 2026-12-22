/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.CycleInventoryTransport
meta import CSLibExt.Algorithms.Lean.Graph.CycleInventoryTransport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! The best cut changes with the tolls, even for the same inventories. -/

namespace Cslib.Algorithms.Lean.CycleInventoryTransport.Tests

private def a : Fin 4 → ℕ := ![3,0,0,0]
private def b : Fin 4 → ℕ := ![0,0,0,3]
private def w : Fin 4 → ℕ := ![10,1,1,1]

-- Independently, the potential (0,1,2,3) gives a gain of nine from a to b.
-- Any balanced flow pays at least that potential gain, including reverse trips.
example {ys} (ok : replay a ys = some b) : 9 ≤ bill w ys := by
  obtain ⟨f,h,lb⟩ := replay_lower w ok
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  change 3 + f 0 = 0 + f 1 at h0; change 0 + f 1 = 0 + f 2 at h1
  change 0 + f 2 = 0 + f 3 at h2
  apply le_trans _ lb; simp [charge,Fin.sum_univ_succ,w]
  have l := neg_le_abs (f 0); have z := abs_nonneg (f 0)
  have p := le_abs_self (f 1); have q := le_abs_self (f 2); have r := le_abs_self (f 3)
  omega

private def check : IO Unit := do
  let some (k,ms) := solve a b w | throw (IO.userError "equal totals rejected")
  unless k == 9 && ms.length == 9 && ms.all (fun e => e.1 != 0 && e.2) do
    throw (IO.userError "nine cheap moves beat three expensive wraparound moves")
  unless solve a b (fun _ => 1) == some (3,[(0,false),(0,false),(0,false)]) do
    throw (IO.userError "uniform costs favor the wraparound edge")
  unless (solve a b (fun _ => 0)).map Prod.fst == some 0 && solve a a w == some (0,[]) do
    throw (IO.userError "all-zero tolls and already settled inventories")
  unless (solve a (fun _ => 0) w).isNone do throw (IO.userError "mismatched total inventory")

#eval check

end Cslib.Algorithms.Lean.CycleInventoryTransport.Tests
