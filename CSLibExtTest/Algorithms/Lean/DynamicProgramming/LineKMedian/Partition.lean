/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Partition
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Partition
import Mathlib.Data.Fin.VecNotation

/-! A sublist is partitioned on its own original client indices. -/

namespace Cslib.Algorithms.Lean.LineKMedian.PartitionTests

private def check : IO Unit := do
  let p : Fin 4 → ℤ := ![-10,-1,5,12]
  let xs : List (Fin 4) := [1,2,3]
  unless partition p (fun _ => 1) xs 2 == some (6,[(1,[1,2]),(3,[3])]) do
    throw (IO.userError "the cheaper of the two splits groups indices 1 and 2")
  -- The raw routine uses list order, not coordinate order. With one center it
  -- chooses index 1 at 100; center 2 at coordinate 1 is strictly cheaper.
  let scrambled : Fin 3 → ℤ := ![0,100,1]
  let labels : List (Fin 3) := [0,1,2]
  unless partition scrambled (fun _ => 1) labels 1 == some (199,[(1,labels)]) &&
      loss scrambled (fun _ => 1) labels 1 == 100 do
    throw (IO.userError "unchecked order is not an optimality certificate")
  unless (partition p (fun _ => 1) xs 0).isNone && partition p (fun _ => 0) [] 0 == some (0,[]) do
    throw (IO.userError "infeasible is distinct from empty")

#eval check

end Cslib.Algorithms.Lean.LineKMedian.PartitionTests
