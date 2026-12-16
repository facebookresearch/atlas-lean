/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRouting

namespace CSLibExtTest.EulerianTurningCostRouting

open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

example : (switchSchedule 3).length = 18 := by decide

example : ∃ moves : List (Fin 3 × Fin 3), moves.Sublist (switchSchedule 3) ∧
    (moves.map fun p => Equiv.swap p.1 p.2).prod = Equiv.swap 0 1 * Equiv.swap 1 2 :=
  exists_swap_sublist_switchSchedule _

end CSLibExtTest.EulerianTurningCostRouting
