/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.PathMinimumLatency.Table
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.PathMinimumLatency.Table
meta import Mathlib.Data.Nat.Dist

/-! The two different current endpoints yield different optimal continuations. -/

namespace Cslib.Algorithms.Lean.PathMinimumLatency.TableTests

-- The visited interval is [1,3] on the five-vertex unit path; 0 and 4 remain.
example : waiting 5 1 1 = ({0,4} : Finset ℕ) := by decide
example : (diagonal Nat.dist 5 2).size = 3 := diagonal_size ..

private def check : IO Unit := do
  let row := diagonal Nat.dist 5 2
  unless row[1]? == some ((6,[0,4]),(6,[4,0])) do
    throw (IO.userError "one pending vertex on each side")
  unless (diagonal Nat.dist 1 0)[0]? == some ((0,[]),(0,[])) do
    throw (IO.userError "no pending vertices")

#eval check

end Cslib.Algorithms.Lean.PathMinimumLatency.TableTests
