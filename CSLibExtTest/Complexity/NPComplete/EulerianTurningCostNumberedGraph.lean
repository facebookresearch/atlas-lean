/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostNumberedGraph

open scoped NNRat

namespace CSLibExtTest.EulerianTurningCostNumberedGraph

open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- Two parallel edges, with only their shared turn at vertex zero assigned cost one. -/
def parallel : NumberedGraph 2 2 where
  endpoint _ := (0, 1)
  loopless _ := by decide
  weight v p := if v = 0 ∧ p = s((0 : Fin 2), 1) then 1 else 0
  zero_one v p := by split <;> simp

example : parallel.instanceData.2.1 = [(0, 1), (0, 1)] := by decide

example : parallel.costRows = [(0, 0, 1, 1, 1)] := by decide

example : parallel.instanceData.pairCost 0 1 0 = 1 := by
  simpa [parallel, Sym2.eq_swap] using parallel.instanceData_pairCost 0 1 0

example : parallel.instanceData.pairCost 1 0 1 = 0 := by
  simpa [parallel] using parallel.instanceData_pairCost 1 0 1

example : parallel.instanceData.WellFormed := parallel.instanceData_wellFormed

end CSLibExtTest.EulerianTurningCostNumberedGraph
