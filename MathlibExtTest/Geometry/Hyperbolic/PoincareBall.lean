/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.PoincareBall

/-!
# Tests for the Poincaré ball model
-/

open MathlibExt.Hyperbolic

namespace MathlibExt.Hyperbolic.PoincareBall.Test

-- A point of the ball at Euclidean distance `1/2` from the centre is at hyperbolic distance
-- `log 3` from it.
example (n : ℕ) (x : PoincareBall n) (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 / 2) :
    dist (origin n) x = Real.log 3 := by
  rw [dist_origin, hx]
  norm_num

-- Two points at Euclidean distance `1` from each other and `1/2` from the centre (for instance
-- `±1/2` on a diameter) are at hyperbolic distance `arcosh (41/9)`.
example (n : ℕ) (x y : PoincareBall n) (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 / 2)
    (hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 / 2)
    (hxy : ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ = 1) :
    Real.cosh (dist x y) = 41 / 9 := by
  rw [cosh_dist, hx, hy, hxy]
  norm_num

-- The topology of the metric is, by definition, the subspace topology of the ball.
example (n : ℕ) :
    (inferInstance : TopologicalSpace (PoincareBall n)) =
      TopologicalSpace.induced ((↑) : PoincareBall n → EuclideanSpace ℝ (Fin n)) inferInstance :=
  rfl

-- The centre of the ball corresponds to the base point `(1, 0)` of the hyperboloid, and the map
-- to the hyperboloid preserves distances.
example (n : ℕ) (x : PoincareBall n) :
    dist (Hyperboloid.origin n) x.toHyperboloid = dist (origin n) x := by
  rw [← toHyperboloid_origin, dist_toHyperboloid]

-- Points of the ball converge in the hyperbolic metric iff they converge in `ℝⁿ`.
example (n : ℕ) (u : ℕ → PoincareBall n) (x : PoincareBall n) :
    Filter.Tendsto u Filter.atTop (nhds x) ↔
      Filter.Tendsto (fun k => (u k : EuclideanSpace ℝ (Fin n))) Filter.atTop
        (nhds (x : EuclideanSpace ℝ (Fin n))) :=
  isEmbedding_coe.tendsto_nhds_iff

-- Closed hyperbolic balls in the Poincaré ball are compact.
example (n : ℕ) (x : PoincareBall n) (r : ℝ) : IsCompact (Metric.closedBall x r) :=
  isCompact_closedBall x r

-- The Poincaré ball is a geodesic space.
example (n : ℕ) : Metric.IsGeodesicSpace (PoincareBall n) := isGeodesicSpace n

end MathlibExt.Hyperbolic.PoincareBall.Test
