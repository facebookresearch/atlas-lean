/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ConvexPolygonDistanceEnergy
import MathlibExt.Geometry.TwoPointDistanceEnergy

/-! # Tests for the distance energy of convex polygons -/

open MathlibExt.Geometry.ConvexPolygonDistanceEnergyErdosProblem94Wanted

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable section

local instance : DecidableEq Plane := Classical.decEq Plane

-- One unordered pair, at one nonzero distance, gives energy one.
example :
    let a : Plane := 0
    let b : Plane := EuclideanSpace.single 0 1
    ∑ u ∈ distanceSet ({a, b} : Finset Plane),
      (distanceMultiplicity ({a, b} : Finset Plane) u : ℝ) ^ 2 = 1 := by
  intro a b
  have hab : a ≠ b := by
    intro h
    have hcoord := congrArg (fun p : Plane ↦ p 0) h
    simp [a, b] at hcoord
  exact sum_sq_distanceMultiplicity_pair hab

end

-- The existence statement is available as a theorem from the production module.
example : convexPositionDistanceEnergy := convexPositionDistanceEnergy_holds
