/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.Indexed
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.Indexed
import Mathlib.Algebra.Order.Field.Rat
meta import Mathlib.Algebra.Order.Field.Rat

/-! Duplicate subsets retain their distinct original indices. A zero-time hit is not a miss. -/

namespace Cslib.Algorithms.Lean.MinSumSetCover.TestsIndexed

private def check : IO Unit := do
  let sets : List (Finset ℕ) := [{0},{0},{1},∅]; let U : Finset ℕ := {0,1}
  let w := fun x : ℕ => if x=0 then (1/2:ℚ) else 2
  let some (v,q) := indexed sets U w | throw (IO.userError "missing")
  unless v == 3 && (q.map Fin.val).mergeSort == [0,1,2,3] && (q.map Fin.val).head? == some 2 do
    throw (IO.userError "weights are on elements, not sets")
  unless (charges (fun _ : ℕ => U) U (fun _ => 5) (fun _ => 0) ∅ [42]).sum == 0 do
    throw (IO.userError "free but effective first action")
#eval check

end Cslib.Algorithms.Lean.MinSumSetCover.TestsIndexed
