/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import MathlibExt.Geometry.Spherical.SphericalLawOfCosines

@[expose] public section

/-!
# Spherical polygonal arms

On the unit sphere in three-dimensional Euclidean space, the length of a shorter
arc is its central angle. At a vertex, projecting the two neighboring points to
the tangent plane gives the directions of the two incident arcs. For a spherical
triangle with two equal corresponding sides, the order of the included angles
is the order of the opposite side lengths.

## References

* I. Pak, *Lectures on Discrete and Polyhedral Geometry*, Lemma 22.3 and §22.5
  (the case of three vertices), <https://www.math.ucla.edu/~pak/geompol8.pdf>.
-/

open scoped BigOperators InnerProductSpace

namespace MetaMathlibExt.SphericalArm

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- A point on the unit sphere in three-dimensional real Euclidean space. -/
noncomputable abbrev Point := Metric.sphere (0 : E) 1

/-- The angle at the origin between two unit vectors. It is the length of a shortest great-circle
arc joining their endpoints. -/
noncomputable def distance (u v : Point) : ℝ :=
  InnerProductGeometry.angle (u : E) (v : E)

/-- Orthogonal projection of the position vector of `u` onto the plane perpendicular to `w`. -/
noncomputable def tangent (u w : Point) : E :=
  (u : E) - ⟪(u : E), (w : E)⟫_ℝ • (w : E)

/-- The angle at `w` between the shorter arcs from `w` to `u` and `v`, measured using tangent
vectors. When an endpoint equals `w` or its antipode, its tangent vector is zero and the definition
uses Mathlib's angle convention for zero vectors. -/
noncomputable def interiorAngle (u w v : Point) : ℝ :=
  InnerProductGeometry.angle (tangent u w) (tangent v w)

/-- The signed scalar triple product of the three unit vectors. For a directed shorter arc from
`u` to `v`, its sign records the side of the corresponding great circle on which `z` lies. -/
noncomputable def sideSign (u v z : Point) : ℝ :=
  dotProduct (crossProduct (fun i => (u : E) i) (fun i => (v : E) i)) (fun i => (z : E) i)

/-- A cyclic list of distinct vertices of a nondegenerate convex spherical polygon in an open
hemisphere. The final edge returns to the first vertex. Every oriented edge supports all the
vertices on the same closed side, with one choice of orientation for the whole list. Some three
vertices have nonzero scalar triple product, so the polygon does not lie on a great circle. -/
def IsConvexSphericalPolygon {n : ℕ} (x : Fin (n + 3) → Point) : Prop :=
  Function.Injective x ∧
    (∃ h : E, ∀ i, 0 < ⟪h, (x i : E)⟫_ℝ) ∧
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j, 0 ≤ s * sideSign (x i) (x (i + 1)) (x j)) ∧
    ∃ i j k, sideSign (x i) (x j) (x k) ≠ 0

private theorem norm_point (u : Point) : ‖(u : E)‖ = 1 := by
  have hu := u.property
  change dist (u : E) 0 = 1 at hu
  rwa [dist_eq_norm, sub_zero] at hu

private theorem inner_eq_sum (x y : E) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

/-- The cosine of the distance on the unit sphere is the Euclidean inner product. -/
theorem cos_distance (u v : Point) : Real.cos (distance u v) = ⟪(u : E), (v : E)⟫_ℝ := by
  rw [distance, InnerProductGeometry.cos_angle, norm_point, norm_point, mul_one, div_one]

private theorem tangent_coord (u w : Point) (i : Fin 3) :
    tangent u w i = (u : E) i - (∑ j, (u : E) j * (w : E) j) * (w : E) i := by
  change (u : E) i - ⟪(u : E), (w : E)⟫_ℝ * (w : E) i = _
  rw [inner_eq_sum]

private theorem norm_eq_sqrt_sum (x : E) : ‖x‖ = Real.sqrt (∑ i, x i * x i) := by
  rw [← inner_eq_sum, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

private theorem inner_tangent (u w v : Point) :
    ⟪tangent u w, tangent v w⟫_ℝ =
      ⟪(u : E), (v : E)⟫_ℝ - ⟪(u : E), (w : E)⟫_ℝ * ⟪(v : E), (w : E)⟫_ℝ := by
  have hw : ⟪(w : E), (w : E)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_point, one_pow]
  simp only [tangent, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hw, real_inner_comm (v : E) (w : E)]
  ring

/-- The spherical cosine law in terms of shorter arc distances and tangent angles. The two sides
incident to `w` are required to have lengths in `(0, π)`. -/
theorem cos_distance_eq (u w v : Point) (hu : distance u w ∈ Set.Ioo 0 Real.pi)
    (hv : distance v w ∈ Set.Ioo 0 Real.pi) :
    Real.cos (distance u v) = Real.cos (distance v w) * Real.cos (distance u w) +
      Real.sin (distance v w) * Real.sin (distance u w) * Real.cos (interiorAngle u w v) := by
  have hunit (x : Point) : (∑ i, (x : E) i * (x : E) i) = 1 := by
    rw [← inner_eq_sum, real_inner_self_eq_norm_sq, norm_point, one_pow]
  refine MetaMathlibExt.spherical_law_of_cosines_general _ _ _ _
    (fun i => (u : E) i) (fun i => (v : E) i) (fun i => (w : E) i) hv hu
    (hunit u) (hunit v) (hunit w) ?_ ?_ ?_ ?_
  · rw [← inner_eq_sum, cos_distance]
  · rw [← inner_eq_sum, cos_distance]
  · rw [← inner_eq_sum, cos_distance]
  · change Real.cos (InnerProductGeometry.angle (tangent u w) (tangent v w)) = _
    rw [InnerProductGeometry.cos_angle (tangent u w) (tangent v w), inner_tangent u w v]
    rw [norm_eq_sqrt_sum (tangent u w), norm_eq_sqrt_sum (tangent v w)]
    simp only [tangent_coord, inner_eq_sum]

/-- Fixing the two incident side lengths in `(0, π)`, the opposite side length of a spherical
triangle is ordered exactly as the included angle. -/
theorem distance_le_iff_interiorAngle_le (u w v u' w' v' : Point)
    (hu : distance u w ∈ Set.Ioo 0 Real.pi) (hv : distance v w ∈ Set.Ioo 0 Real.pi)
    (hu' : distance u w = distance u' w') (hv' : distance v w = distance v' w') :
    distance u v ≤ distance u' v' ↔ interiorAngle u w v ≤ interiorAngle u' w' v' := by
  have hd (a b : Point) : distance a b ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have ha (a b c : Point) : interiorAngle a b c ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg (tangent a b) (tangent c b),
      InnerProductGeometry.angle_le_pi (tangent a b) (tangent c b)⟩
  have hpos : 0 < Real.sin (distance v w) * Real.sin (distance u w) :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2) (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)
  calc
    _ ↔ Real.cos (distance u' v') ≤ Real.cos (distance u v) :=
      (Real.strictAntiOn_cos.le_iff_ge (hd u' v') (hd u v)).symm
    _ ↔ Real.cos (interiorAngle u' w' v') ≤ Real.cos (interiorAngle u w v) := by
      rw [cos_distance_eq u w v hu hv,
        cos_distance_eq u' w' v' (hu' ▸ hu) (hv' ▸ hv), ← hu', ← hv',
        add_le_add_iff_left, mul_le_mul_iff_of_pos_left hpos]
    _ ↔ _ := Real.strictAntiOn_cos.le_iff_ge (ha u' w' v') (ha u w v)

/-- Fixing the two incident side lengths in `(0, π)`, equality of the opposite side lengths of two
spherical triangles is equivalent to equality of their included angles. -/
theorem distance_eq_iff_interiorAngle_eq (u w v u' w' v' : Point)
    (hu : distance u w ∈ Set.Ioo 0 Real.pi) (hv : distance v w ∈ Set.Ioo 0 Real.pi)
    (hu' : distance u w = distance u' w') (hv' : distance v w = distance v' w') :
    distance u v = distance u' v' ↔ interiorAngle u w v = interiorAngle u' w' v' := by
  rw [le_antisymm_iff, le_antisymm_iff,
    distance_le_iff_interiorAngle_le u w v u' w' v' hu hv hu' hv',
    distance_le_iff_interiorAngle_le u' w' v' u w v (hu' ▸ hu) (hv' ▸ hv) hu'.symm hv'.symm]

end MetaMathlibExt.SphericalArm

end
