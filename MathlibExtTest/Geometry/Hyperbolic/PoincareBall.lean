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

-- For `x` in the open ball, a sequence converges to `x` in the hyperbolic metric iff its Euclidean
-- images converge to the image of `x`. (A sequence tending to the boundary sphere in `ℝⁿ` has no
-- hyperbolic limit.)
example (n : ℕ) (u : ℕ → PoincareBall n) (x : PoincareBall n) :
    Filter.Tendsto u Filter.atTop (nhds x) ↔
      Filter.Tendsto (fun k => (u k : EuclideanSpace ℝ (Fin n))) Filter.atTop
        (nhds (x : EuclideanSpace ℝ (Fin n))) :=
  isEmbedding_coe.tendsto_nhds_iff

-- The inverse of the isometry with the hyperboloid is `(t, y) ↦ y / (1 + t)`: for a unit vector
-- `e`, the upper-sheet point `(5/3, (4/3) • e)` goes to the point `(1/2) • e` of the ball.
example (n : ℕ) (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    let p : Hyperboloid n := ⟨((5 / 3 : ℝ), (4 / 3 : ℝ) • e), by
      refine ⟨?_, by norm_num⟩
      rw [lorentzForm_self, norm_smul, he]
      norm_num⟩
    ((isometryEquivHyperboloid n).symm p : EuclideanSpace ℝ (Fin n)) = (1 / 2 : ℝ) • e := by
  intro p
  rw [isometryEquivHyperboloid_symm_apply, coe_ofHyperboloid]
  change (1 + (5 / 3 : ℝ))⁻¹ • ((4 / 3 : ℝ) • e) = _
  rw [smul_smul]
  norm_num

-- `ofHyperboloid` inverts `toHyperboloid` on both sides.
example (n : ℕ) (p : Hyperboloid n) : (ofHyperboloid p).toHyperboloid = p :=
  toHyperboloid_ofHyperboloid p

example (n : ℕ) (x : PoincareBall n) : ofHyperboloid x.toHyperboloid = x :=
  ofHyperboloid_toHyperboloid x

-- Closed hyperbolic balls in the Poincaré ball are compact.
example (n : ℕ) (x : PoincareBall n) (r : ℝ) : IsCompact (Metric.closedBall x r) :=
  isCompact_closedBall x r

-- The Poincaré ball is a geodesic space.
example (n : ℕ) : Metric.IsGeodesicSpace (PoincareBall n) := isGeodesicSpace n

end MathlibExt.Hyperbolic.PoincareBall.Test
