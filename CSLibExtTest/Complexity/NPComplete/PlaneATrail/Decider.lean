/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlaneATrail.DeciderCorrect

/-!
# Tests for the plane A-trail decider

The two-vertex map with four parallel edges, with rotations `0, 1, 2, 3` and `3, 2, 1, 0`, is a
connected four-regular plane map with four faces. Its two A-trails at the first vertex use either
the transitions `{0, 1}, {2, 3}` or `{1, 2}, {3, 0}`, so pricing the four consecutive pairs there at
`1` makes every A-trail cost `2`. The decider and `decider_eq` then settle `IsYes` on both sides
of that optimum, and reject a vertex count above the number of rotations and a non-plane
rotation system.
-/

namespace CSLibExtTest.PlaneATrailDecider

open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- Four parallel edges between two vertices, with a planar rotation system, the cost entries
`C` and the bound `a / b`. -/
def theta (C : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (a b : ℕ) : PlaneTurningCostInstance :=
  ((2, [(0, 1), (0, 1), (0, 1), (0, 1)], C, a, b), [[0, 1, 2, 3], [3, 2, 1, 0]])

/-- Cost `1` on each of the four consecutive transition pairs at vertex `0`. -/
def unitCosts : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 1, 1, 1), (0, 1, 2, 1, 1), (0, 2, 3, 1, 1), (0, 3, 0, 1, 1)]

/-- The rotation system has `m + 2 - n = 4` faces. -/
example : (theta [] 0 1).facesCount = 4 := by decide

/-- With no listed costs every A-trail costs `0`, so bound `0` is met. -/
example : (theta [] 0 1).decider = true := by decide

/-- The same order at both vertices gives two faces, so the map is not plane. -/
example : PlaneTurningCostInstance.facesCount
    ((2, [(0, 1), (0, 1), (0, 1), (0, 1)], [], 0, 1), [[0, 1, 2, 3], [0, 1, 2, 3]]) = 2 := by
  decide

example : PlaneTurningCostInstance.decider
    ((2, [(0, 1), (0, 1), (0, 1), (0, 1)], [], 0, 1), [[0, 1, 2, 3], [0, 1, 2, 3]]) = false := by
  decide

/-- A vertex count above the number of rotations is rejected. -/
example : PlaneTurningCostInstance.decider
    ((3, [(0, 1), (0, 1), (0, 1), (0, 1)], [], 0, 1), [[0, 1, 2, 3], [3, 2, 1, 0]]) = false := by
  decide

/-- The tree cost of the unit costs is the optimum `2`. -/
example : (theta unitCosts 2 1).treeCostF = (2, 1) := by decide

open Classical in
/-- Every A-trail of `theta unitCosts` costs `2`, so the bound `2` is met. -/
example : (theta unitCosts 2 1).IsYes :=
  of_decide_eq_true
    ((PlaneTurningCostInstance.decider_eq (i := theta unitCosts 2 1)).symm.trans (by decide))

open Classical in
/-- No A-trail of `theta unitCosts` costs at most `3 / 2`. -/
example : ¬ (theta unitCosts 3 2).IsYes :=
  of_decide_eq_false
    ((PlaneTurningCostInstance.decider_eq (i := theta unitCosts 3 2)).symm.trans (by decide))

end CSLibExtTest.PlaneATrailDecider
