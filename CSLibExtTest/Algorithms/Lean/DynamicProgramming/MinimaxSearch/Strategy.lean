/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Strategy
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Strategy

/-! Repeated probes are legal competitors; free non-key separators are not. -/

namespace Cslib.Algorithms.Lean.MinimaxSearch.TestsStrategy

private def redundant : BinaryTree ℕ :=
  .node 1 (.node 1 (.node 0 .nil .nil) .nil) (.node 2 .nil .nil)
example : ∀ x ∈ [0,1,2], BinarySearchTree.contains x redundant = true := by decide
example : probes 0 redundant = [1,1,0] := rfl

-- Probes at 1 and 3 would be free but they are not original keys of [0,2,4].
private def separators : BinaryTree ℕ :=
  .node 1 (.node 0 .nil .nil) (.node 3 (.node 2 .nil .nil) (.node 4 .nil .nil))
private def fee (q : ℕ) := if q % 2 = 1 then 0 else 10
example : ∀ x ∈ [0,2,4], BinarySearchTree.contains x separators = true ∧
    bill fee x separators = 10 := by decide
private def check : IO Unit := do
  unless (solve fee [0,2,4]).1 == 20 do throw (IO.userError "free external separator admitted")
#eval check

end Cslib.Algorithms.Lean.MinimaxSearch.TestsStrategy
