/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.AngleMetric
public import MathlibExt.Geometry.Spherical.Trigonometry
import MathlibExt.Geometry.Spherical.SphericalLawOfCosines

@[expose] public section

/-!
# Spherical polygonal arms

On the unit sphere, we use the angular metric `InnerProductGeometry.sphereAngleMetricSpace`
and the angle `InnerProductGeometry.sphericalAngle` between the two tangent directions.
For two triangles with the same incident lengths in `(0, π)`, the order of the included angles
is exactly the order of the opposite side lengths, even if an opposite length is `0` or `π`.

## References

* I. Pak, *Lectures on Discrete and Polyhedral Geometry*, §41.2 and Proposition 41.3,
  <https://www.math.ucla.edu/~pak/geompol8.pdf>.
-/

open InnerProductGeometry
open scoped BigOperators InnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Point" => Metric.sphere (0 : E) 1
local notation "arc" =>
  @Dist.dist Point (@PseudoMetricSpace.toDist Point
    (@MetricSpace.toPseudoMetricSpace Point (sphereAngleMetricSpace E)))

namespace MetaMathlibExt.SphericalArm

/-- A cyclic list of distinct vertices of a nondegenerate convex spherical polygon in an open
hemisphere. The final edge returns to the first vertex. Every oriented edge supports all the
vertices on the same closed side, with one choice of orientation for the whole list. Some three
vertices have nonzero scalar triple product, so the polygon does not lie on a great circle.
The closed support inequalities allow straight vertex angles. -/
def IsConvexSphericalPolygon {n : ℕ} (x : Fin (n + 3) → Point) : Prop :=
  let side (u v z : Point) := ⟪EuclideanSpace.cross (u : E) (v : E), (z : E)⟫_ℝ
  Function.Injective x ∧
    (∃ h : E, ∀ i, 0 < ⟪h, (x i : E)⟫_ℝ) ∧
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j, 0 ≤ s * side (x i) (x (i + 1)) (x j)) ∧
    ∃ i j k, side (x i) (x j) (x k) ≠ 0

end MetaMathlibExt.SphericalArm

namespace InnerProductGeometry

private theorem inner_eq_sum (x y : E) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

private theorem tangent_coord (u w : Point) (i : Fin 3) :
    sphereTangent w u i = (u : E) i - (∑ j, (u : E) j * (w : E) j) * (w : E) i := by
  change (u : E) i - ⟪(w : E), (u : E)⟫_ℝ * (w : E) i = _
  rw [real_inner_comm (u : E) (w : E), inner_eq_sum]

private theorem norm_eq_sqrt_sum (x : E) : ‖x‖ = Real.sqrt (∑ i, x i * x i) := by
  rw [← inner_eq_sum, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

private theorem inner_tangent (u w v : Point) :
    ⟪sphereTangent w u, sphereTangent w v⟫_ℝ =
      ⟪(u : E), (v : E)⟫_ℝ - ⟪(u : E), (w : E)⟫_ℝ * ⟪(v : E), (w : E)⟫_ℝ := by
  have hw : ⟪(w : E), (w : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  simp only [sphereTangent, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hw, real_inner_comm (u : E) (w : E),
    real_inner_comm (v : E) (w : E)]
  ring

/-- **Spherical cosine law for unbundled vertices.** Let `a` and `b` be the angular distances
from the other two vertices to `w`, both in `(0, π)`. For opposite length `c` and included
spherical angle `C` at `w`, `cos c = cos a * cos b + sin a * sin b * cos C`. The opposite
side may have length `0` or `π`. -/
theorem cos_dist_eq (u w v : Point) (hu : arc u w ∈ Set.Ioo 0 Real.pi)
    (hv : arc v w ∈ Set.Ioo 0 Real.pi) :
    Real.cos (arc u v) = Real.cos (arc v w) * Real.cos (arc u w) +
      Real.sin (arc v w) * Real.sin (arc u w) * Real.cos (sphericalAngle w u v) := by
  simp only [sphereAngleMetricSpace_dist] at hu hv ⊢
  have hunit (x : Point) : (∑ i, (x : E) i * (x : E) i) = 1 := by
    rw [← inner_eq_sum, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  refine MetaMathlibExt.spherical_law_of_cosines_general _ _ _ _
    (fun i => (u : E) i) (fun i => (v : E) i) (fun i => (w : E) i) hv hu
    (hunit u) (hunit v) (hunit w) ?_ ?_ ?_ ?_
  · rw [← inner_eq_sum,
      inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere w)]
  · rw [← inner_eq_sum,
      inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere w)]
  · rw [← inner_eq_sum,
      inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
  · change Real.cos (angle (sphereTangent w u) (sphereTangent w v)) = _
    rw [cos_angle (sphereTangent w u) (sphereTangent w v), inner_tangent u w v]
    rw [norm_eq_sqrt_sum (sphereTangent w u), norm_eq_sqrt_sum (sphereTangent w v)]
    simp only [tangent_coord, inner_eq_sum]

/-- Consider two triples of unit vectors `(u, w, v)` and `(u', w', v')` with equal corresponding
incident angular lengths `d(u, w) = d(u', w')` and `d(v, w) = d(v', w')`, both in `(0, π)`.
Then `d(u, v) ≤ d(u', v')` if and only if the included angle at `w` is at most that at `w'`. -/
theorem dist_le_iff_sphericalAngle_le (u w v u' w' v' : Point)
    (hu : arc u w ∈ Set.Ioo 0 Real.pi) (hv : arc v w ∈ Set.Ioo 0 Real.pi)
    (hu' : arc u w = arc u' w') (hv' : arc v w = arc v' w') :
    arc u v ≤ arc u' v' ↔ sphericalAngle w u v ≤ sphericalAngle w' u' v' := by
  have hd (a b : Point) : arc a b ∈ Set.Icc 0 Real.pi := by
    rw [sphereAngleMetricSpace_dist]
    exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have ha (w u v : Point) : sphericalAngle w u v ∈ Set.Icc 0 Real.pi :=
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hpos : 0 < Real.sin (arc v w) * Real.sin (arc u w) :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2) (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)
  calc
    _ ↔ Real.cos (arc u' v') ≤ Real.cos (arc u v) :=
      (Real.strictAntiOn_cos.le_iff_ge (hd u' v') (hd u v)).symm
    _ ↔ Real.cos (sphericalAngle w' u' v') ≤ Real.cos (sphericalAngle w u v) := by
      rw [cos_dist_eq u w v hu hv,
        cos_dist_eq u' w' v' (hu' ▸ hu) (hv' ▸ hv), ← hu', ← hv',
        add_le_add_iff_left, mul_le_mul_iff_of_pos_left hpos]
    _ ↔ _ := Real.strictAntiOn_cos.le_iff_ge (ha w' u' v') (ha w u v)

/-- For two triples of unit vectors `(u, w, v)` and `(u', w', v')`, assume the two corresponding
incident angular lengths `d(u, w) = d(u', w')` and `d(v, w) = d(v', w')` are in `(0, π)`.
Then the opposite lengths `d(u, v)` and `d(u', v')` are equal if and only if the included
spherical angles at `w` and `w'` are equal. -/
theorem dist_eq_iff_sphericalAngle_eq (u w v u' w' v' : Point)
    (hu : arc u w ∈ Set.Ioo 0 Real.pi) (hv : arc v w ∈ Set.Ioo 0 Real.pi)
    (hu' : arc u w = arc u' w') (hv' : arc v w = arc v' w') :
    arc u v = arc u' v' ↔ sphericalAngle w u v = sphericalAngle w' u' v' := by
  rw [le_antisymm_iff, le_antisymm_iff,
    dist_le_iff_sphericalAngle_le u w v u' w' v' hu hv hu' hv',
    dist_le_iff_sphericalAngle_le u' w' v' u w v (hu' ▸ hu) (hv' ▸ hv) hu'.symm hv'.symm]

end InnerProductGeometry

end
