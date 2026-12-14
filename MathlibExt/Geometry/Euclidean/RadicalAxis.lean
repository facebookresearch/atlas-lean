/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radical axis of two circles

For spheres in a real inner product space, the equal-power locus of distinct centers is an
orthogonal affine subspace through an explicit point of the line of centers. In dimension two,
it is a line; any two distinct common points determine that line.

## References

* R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and
  the Circle*, Houghton Mifflin, 1929, §45, pp. 31–32.
* K. S. Kedlaya, [*Geometry Unbound*](https://kskedlaya.org/geometryunbound/gu-060118.pdf), §6.2.
-/

public section

open scoped Affine InnerProductSpace Pointwise

namespace EuclideanGeometry.Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The point on the line of centers at parameter `(d² + r₁² - r₂²) / (2 d²)` from the
first center to the second, where `d` is the distance between distinct centers. When the centers
coincide the definition returns their common center. -/
noncomputable def radicalAxisPoint (s t : Sphere E) : E :=
  AffineMap.lineMap s.center t.center
    ((‖t.center - s.center‖ ^ 2 + s.radius ^ 2 - t.radius ^ 2) /
      (2 * ‖t.center - s.center‖ ^ 2))

/-- The explicit affine parameter for the radical-axis point on the line of centers. -/
theorem radicalAxisPoint_eq_lineMap (s t : Sphere E) :
    radicalAxisPoint s t =
      AffineMap.lineMap s.center t.center
        ((‖t.center - s.center‖ ^ 2 + s.radius ^ 2 - t.radius ^ 2) /
          (2 * ‖t.center - s.center‖ ^ 2)) := by
  rw [radicalAxisPoint]

/-- The affine subspace through `radicalAxisPoint` perpendicular to the line of centers.
The equal-power characterization assumes distinct centers. -/
noncomputable def radicalAxis (s t : Sphere E) : AffineSubspace ℝ E :=
  AffineSubspace.mk' (radicalAxisPoint s t) (ℝ ∙ (t.center - s.center))ᗮ

/-- The radical axis is the translate through the axis point of the orthogonal complement
of the span of the displacement between the centers. -/
theorem radicalAxis_eq_mk' (s t : Sphere E) :
    radicalAxis s t = AffineSubspace.mk' (radicalAxisPoint s t) (ℝ ∙ (t.center - s.center))ᗮ := by
  rw [radicalAxis]

/-- The direction of the radical axis is perpendicular to the line of centers. -/
theorem direction_radicalAxis (s t : Sphere E) :
    (radicalAxis s t).direction = (ℝ ∙ (t.center - s.center))ᗮ := by
  rw [radicalAxis_eq_mk', AffineSubspace.direction_mk']

/-- The displayed point belongs to the line of centers. -/
theorem radicalAxisPoint_mem_line (s t : Sphere E) :
    radicalAxisPoint s t ∈ line[ℝ, s.center, t.center] :=
  AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- For spheres with distinct centers, the difference of powers is twice the inner product
of the displacement from the axis point with the vector from the first center to the second. -/
theorem power_sub_power_eq_two_inner (s t : Sphere E) (hc : s.center ≠ t.center) (x : E) :
    s.power x - t.power x =
      2 * ⟪x - radicalAxisPoint s t, t.center - s.center⟫_ℝ := by
  let d := t.center - s.center
  let y := x - s.center
  let z := ‖d‖ ^ 2
  let u := z + s.radius ^ 2 - t.radius ^ 2
  let a := u / (2 * z)
  have hshift : x - t.center = y - d := by dsimp [y, d]; abel
  have hpoint : x - radicalAxisPoint s t = y - a • d := by
    rw [radicalAxisPoint, AffineMap.lineMap_apply_module']
    change x - (a • d + s.center) = y - a • d
    dsimp [y]
    abel
  have hz : z ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hc.symm))
  have hscale : 2 * (a * z) = u := calc
    2 * (a * z) = a * (2 * z) := by ring
    _ = u := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hz)
  calc
    s.power x - t.power x = (‖y‖ ^ 2 - s.radius ^ 2) - (‖y - d‖ ^ 2 - t.radius ^ 2) := by
      simp only [power, dist_eq_norm, hshift, y]
    _ = 2 * ⟪y, d⟫_ℝ - u := by
      rw [norm_sub_sq_real y d]
      dsimp [u, z]
      ring
    _ = 2 * ⟪x - radicalAxisPoint s t, d⟫_ℝ := by
      rw [hpoint, inner_sub_left y (a • d) d, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change 2 * ⟪y, d⟫_ℝ - u = 2 * (⟪y, d⟫_ℝ - a * z)
      linarith only [hscale]

/-- **Radical axis theorem.** With distinct centers, the equal-power locus is exactly the
orthogonal affine subspace through the displayed point on the line of centers. -/
theorem mem_radicalAxis_iff {s t : Sphere E} (hc : s.center ≠ t.center) (x : E) :
    x ∈ radicalAxis s t ↔ s.power x = t.power x := by
  rw [radicalAxis_eq_mk', AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_left]
  change ⟪x - radicalAxisPoint s t, t.center - s.center⟫_ℝ = 0 ↔ s.power x = t.power x
  rw [← sub_eq_zero (a := s.power x), power_sub_power_eq_two_inner s t hc]
  simp only [mul_eq_zero, two_ne_zero, false_or]

/-- Any common point of two spheres with distinct centers is on their radical axis. -/
theorem mem_radicalAxis_of_mem {s t : Sphere E} (hc : s.center ≠ t.center)
    {x : E} (hxs : x ∈ s) (hxt : x ∈ t) : x ∈ radicalAxis s t :=
  (mem_radicalAxis_iff hc x).mpr
    (((power_eq_zero_iff_mem_sphere (radius_nonneg_of_mem hxs)).mpr hxs).trans
      ((power_eq_zero_iff_mem_sphere (radius_nonneg_of_mem hxt)).mpr hxt).symm)

omit [InnerProductSpace ℝ E] in
/-- For concentric spheres the equality of powers is independent of the point: it holds
precisely when the squared radii agree. -/
theorem power_eq_power_iff_of_center_eq {s t : Sphere E} (hc : s.center = t.center) (x : E) :
    s.power x = t.power x ↔ s.radius ^ 2 = t.radius ^ 2 := by
  simp only [power, hc]
  constructor <;> intro h <;> linarith only [h]

/-- In dimension two the radical axis of distinct centers is a line. -/
theorem finrank_direction_radicalAxis [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {s t : Sphere E} (hc : s.center ≠ t.center) :
    Module.finrank ℝ (radicalAxis s t).direction = 1 := by
  rw [direction_radicalAxis]
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [finrank_span_singleton (sub_ne_zero.mpr hc.symm), hdim]

/-- Two distinct common points of planar circles with distinct centers determine the radical
axis: it is the affine line through their common chord. -/
theorem radicalAxis_eq_line_of_mem
    (hdim : Module.finrank ℝ E = 2) {s t : Sphere E} (hc : s.center ≠ t.center)
    {x y : E} (hxy : x ≠ y) (hxs : x ∈ s) (hxt : x ∈ t) (hys : y ∈ s) (hyt : y ∈ t) :
    radicalAxis s t = line[ℝ, x, y] := by
  haveI : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ (n := 1) hdim
  have hle : line[ℝ, x, y] ≤ radicalAxis s t := by
    apply affineSpan_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨mem_radicalAxis_of_mem hc hxs hxt, mem_radicalAxis_of_mem hc hys hyt⟩
  have hline : Module.finrank ℝ (line[ℝ, x, y] : AffineSubspace ℝ E).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hdir := Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    (hline.trans (finrank_direction_radicalAxis hdim hc).symm)
  exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨x, left_mem_affineSpan_pair _ _ _⟩ hle).symm

end EuclideanGeometry.Sphere
