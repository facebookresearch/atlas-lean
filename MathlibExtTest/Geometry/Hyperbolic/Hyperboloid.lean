/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.Hyperboloid

/-!
# Tests for the hyperboloid model of hyperbolic space
-/

open MathlibExt.Hyperbolic Real

-- The topology of the hyperbolic metric is, by definition, the subspace topology of `ℝ × ℝⁿ`.
example (n : ℕ) :
    (inferInstance : TopologicalSpace (Hyperboloid n)) =
      (instTopologicalSpaceSubtype :
        TopologicalSpace {x : Minkowski n // lorentzForm x x = -1 ∧ 0 < x.1}) :=
  rfl

-- Points of the hyperboloid are determined by their coordinates.
example (n : ℕ) (x y : Hyperboloid n) (h : (x : Minkowski n) = y) : x = y := by
  exact_mod_cast h

-- The hyperboloid is proper, hence complete and locally compact.
example (n : ℕ) : CompleteSpace (Hyperboloid n) := inferInstance

example (n : ℕ) : LocallyCompactSpace (Hyperboloid n) := inferInstance

-- The distance from the base point to the point with space coordinates `u`:
-- `cosh d = √(1 + ‖u‖²)` and `sinh d = ‖u‖`.
example (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    cosh (dist (Hyperboloid.origin n) (Hyperboloid.ofSpace u)) = √(1 + ‖u‖ ^ 2) ∧
      sinh (dist (Hyperboloid.origin n) (Hyperboloid.ofSpace u)) = ‖u‖ :=
  ⟨by rw [Hyperboloid.cosh_dist_origin, Hyperboloid.coe_ofSpace],
    by rw [Hyperboloid.sinh_dist_origin, Hyperboloid.coe_ofSpace]⟩

-- The geodesic line through the base point in the direction of a unit vector `v`.
example (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) (s t : ℝ) :
    ∃ (hxu : lorentzForm (Hyperboloid.origin n : Minkowski n) (0, v) = 0)
      (hu : lorentzForm ((0, v) : Minkowski n) (0, v) = 1),
      dist (Hyperboloid.geodesicLine _ _ hxu hu s) (Hyperboloid.geodesicLine _ _ hxu hu t) =
        |s - t| := by
  refine ⟨by simp [lorentzForm_apply], by simp [lorentzForm_apply, hv], ?_⟩
  exact Hyperboloid.dist_geodesicLine _ _ _ _ s t

-- Forgetting the time coordinate is continuous, and the hyperboloid is connected
-- (it is homeomorphic to `ℝⁿ`).
example (n : ℕ) : Continuous (fun x : Hyperboloid n => (x : Minkowski n).2) :=
  (Hyperboloid.spaceHomeomorph n).continuous

example (n : ℕ) : ConnectedSpace (Hyperboloid n) :=
  (Hyperboloid.spaceHomeomorph n).symm.surjective.connectedSpace
    (Hyperboloid.spaceHomeomorph n).symm.continuous

-- Every pair of points has a midpoint, since the hyperboloid is geodesic.
example (n : ℕ) (x y : Hyperboloid n) :
    ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  obtain ⟨m, h1, h2⟩ := (Hyperboloid.isGeodesicSpace n).exists_dist_eq_dist_eq x y
    (t := dist x y / 2) (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
  exact ⟨m, h1, by rw [h2]; ring⟩

-- Points at distance zero coincide, so their Lorentz product is `-1`.
example (n : ℕ) (x y : Hyperboloid n) (h : dist x y = 0) :
    lorentzForm (x : Minkowski n) y = -1 := by
  rw [dist_eq_zero.mp h]
  exact Hyperboloid.lorentzForm_self_eq_neg_one y
