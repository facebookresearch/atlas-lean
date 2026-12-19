/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.PathMinimumLatency
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.PathMinimumLatency
meta import Mathlib.Data.Nat.Dist
import Mathlib.Data.List.Permutation

/-! Two changes of direction can lower total arrival time despite a longer walk. -/

namespace Cslib.Algorithms.Lean.PathMinimumLatency.Tests

open MetaMathlibExt.Complexity.NPComplete.TravelingRepairman

private abbrev w : List ℕ := [1,3,1,3]
private abbrev s : Fin (w.length + 1) := 2
private def good : List ℕ := [2,3,1,0,4]
private def near : List ℕ := [2,3,4,1,0]

-- The independent lower bound checks the original objective on all 24 possible tails.
private theorem lower : ∀ xs ∈ [0,1,3,4].permutations',
    26 ≤ totalLatency (instanceOf w s 26) (2::xs) := by decide

example : totalLatency (instanceOf w s 26) good = 26 ∧ totalLatency (instanceOf w s 26) near = 28 ∧
    routeLength (instanceOf w s 26) good = 14 ∧ routeLength (instanceOf w s 26) near = 12 := by
  decide

example : TravelingRepairmanFeasible (instanceOf w s 26) := by
  refine ⟨good,by decide, rfl,by decide⟩

example : ¬ TravelingRepairmanFeasible (instanceOf w s 25) := by
  rintro ⟨route,h,first,cost⟩; cases route with
  | nil => contradiction
  | cons u xs =>
    obtain rfl : u = 2 := Option.some.inj first
    have eq : ([2,0,1,3,4] : List ℕ).Perm (List.range 5) := by decide
    have tail := List.Perm.cons_inv (h.trans eq.symm)
    have lb := lower xs (List.mem_permutations'.mpr tail); change _ ≤ 25 at cost
    change 26 ≤ totalLatency (instanceOf w s 25) (2::xs) at lb; omega

private def check : IO Unit := do
  unless solve w s == (26,good) do throw (IO.userError "minimum latency is not shortest distance")
  unless solve [] 0 == (0,[0]) && solve [0,0] 1 == (0,[1,0,2]) do
    throw (IO.userError "singleton and coincident labeled locations")
  unless solve [2,5] 0 == (9,[0,1,2]) && solve [2,5] 2 == (12,[2,1,0]) do
    throw (IO.userError "boundary starts")

#eval check

end Cslib.Algorithms.Lean.PathMinimumLatency.Tests
