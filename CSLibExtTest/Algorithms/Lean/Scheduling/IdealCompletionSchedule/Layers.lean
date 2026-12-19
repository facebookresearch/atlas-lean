/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Scheduling.IdealCompletionSchedule.Layers
meta import CSLibExt.Algorithms.Lean.Scheduling.IdealCompletionSchedule.Layers

/-! Retain one optimum for a set reached in different orders; do not extend deadlocked states. -/

namespace Cslib.Algorithms.Lean.IdealCompletionSchedule.LayersTests

private def jobs : List (ℕ × ℕ) := [(8,1),(1,50),(1,3)]

private def check : IO Unit := do
  let rows := layer jobs [(0,1)] 2
  unless rows.length == 2 && rows.lookup {0,2} == some (12,[2,0]) &&
      rows.lookup {0,1} == some (458,[0,1]) && (rows.lookup {1,2}).isNone do
    throw (IO.userError "only reachable ideals, with the best order for each key")
  let cyclic := [(0,1),(1,0)]
  unless (layer jobs cyclic 1).map Prod.fst == [{2}] && (layer jobs cyclic 2).isEmpty do
    throw (IO.userError "a closed pair containing a cycle is not a schedulable ideal")

#eval check

end Cslib.Algorithms.Lean.IdealCompletionSchedule.LayersTests
