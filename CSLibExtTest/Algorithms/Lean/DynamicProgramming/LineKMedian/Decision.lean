/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Decision
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Decision
import Mathlib.Data.Fin.VecNotation

/-! Client weights appear in the cost rows, not in the facility budget. -/

namespace Cslib.Algorithms.Lean.LineKMedian.DecisionTests

open MetaMathlibExt.Complexity.NPComplete.KMedian

private def p : Fin 3 → ℤ := ![-1,1,4]
private def w : Fin 3 → ℕ := ![3,1,2]

example : (matrixInstance p w 1 12).1 = [[0,6,15],[2,0,3],[10,6,0]] := by decide

example (k b : ℕ) : KMedianFeasible (matrixInstance p w k b) ↔
    ∃ z, solve p w k = some z ∧ z.1 ≤ b := by
  apply feasible_iff; intro i j h; exact (by decide : ∀ a b : Fin 3, a ≤ b → p a ≤ p b) i j h

end Cslib.Algorithms.Lean.LineKMedian.DecisionTests
