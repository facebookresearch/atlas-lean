/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The angle metric on the unit sphere and its isometries

On the unit sphere `Metric.sphere (0 : E) 1` of a real inner product space `E`, the angle
`InnerProductGeometry.angle x y` between two points is a metric, the *angle metric* (or great-circle
distance), and it induces the usual topology of the sphere. A self-map of the sphere preserving
angles is the restriction of a unique linear isometry of `E`, and the surjective isometries of the
angle metric, the angle-preserving permutations of the sphere, form a group isomorphic to
`E ≃ₗᵢ[ℝ] E`. Surjectivity matters in infinite dimension: the right shift on the real Hilbert
space of square-summable sequences preserves angles on the unit sphere but is not surjective.

The metric is given as a definition, `InnerProductGeometry.sphereAngleMetricSpace`, not as an
instance: the sphere keeps the metric induced from `E` (the chord distance).

## Main results

* `InnerProductGeometry.sphereAngleMetricSpace E`: the angle metric on `Metric.sphere (0 : E) 1`.
* `InnerProductGeometry.topology_sphereAngleMetricSpace`: it induces the subspace topology.
* `InnerProductGeometry.norm_sub_le_angle` and
  `InnerProductGeometry.angle_le_mul_norm_sub`: for unit vectors,
  `‖x - y‖ ≤ angle x y ≤ π / 2 * ‖x - y‖`.
* `InnerProductGeometry.existsUnique_linearIsometry_of_angle_eq`: a self-map of the unit sphere
  preserving angles is the restriction of a unique linear isometry `E →ₗᵢ[ℝ] E`;
  `InnerProductGeometry.existsUnique_linearIsometryEquiv_of_angle_eq` is the finite-dimensional
  version with `E ≃ₗᵢ[ℝ] E`.
* `InnerProductGeometry.existsUnique_linearIsometryEquiv_of_angle_eq_of_surjective`: the same for
  a surjective map, in any dimension, with `E ≃ₗᵢ[ℝ] E`.
* `InnerProductGeometry.sphereAngleIsometryGroupMulEquiv`: the group of angle-preserving
  permutations of the unit sphere is isomorphic to `E ≃ₗᵢ[ℝ] E`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer: the spherical metric and the isometries of spherical space.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open Metric
open scoped RealInnerProductSpace

namespace InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The angle metric on the unit sphere of a real inner product space: the distance between `x`
and `y` is the angle `InnerProductGeometry.angle x y ∈ [0, π]`. This is a definition, not an
instance; the instance on `Metric.sphere (0 : E) 1` is the chord distance induced from `E`. -/
@[instance_reducible]
def sphereAngleMetricSpace : MetricSpace (sphere (0 : E) 1) where
  dist x y := angle (x : E) y
  dist_self x := angle_self (ne_zero_of_mem_unit_sphere x)
  dist_comm x y := angle_comm _ _
  dist_triangle x y z := angle_le_angle_add_angle _ _ _
  eq_of_dist_eq_zero {x y} h :=
    Subtype.ext (eq_of_angle_eq_zero_of_norm_eq h
      (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]))

theorem sphereAngleMetricSpace_dist (x y : sphere (0 : E) 1) :
    (sphereAngleMetricSpace E).dist x y = angle (x : E) y :=
  rfl

/-- For unit vectors, `⟪x, y⟫ = 1 - ‖x - y‖ ^ 2 / 2`. -/
private lemma inner_eq_one_sub_norm_sub_sq {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫ = 1 - ‖x - y‖ ^ 2 / 2 := by
  have h := norm_sub_pow_two_real x y
  rw [hx, hy, one_pow] at h
  linarith

/-- For unit vectors, `‖x - y‖ = 2 sin (angle x y / 2)`. -/
private lemma norm_sub_eq_two_mul_sin {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * Real.sin (angle x y / 2) := by
  have hcos : Real.cos (angle x y) = ⟪x, y⟫ := by
    rw [cos_angle, hx, hy, mul_one, div_one]
  have hs := Real.sin_sq_eq_half_sub (angle x y / 2)
  rw [show 2 * (angle x y / 2) = angle x y by ring, hcos,
    inner_eq_one_sub_norm_sub_sq hx hy] at hs
  have hn : 0 ≤ Real.sin (angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_nonneg x y])
      (by linarith [angle_le_pi x y, Real.pi_pos])
  have hc : 0 ≤ ‖x - y‖ := norm_nonneg _
  nlinarith

/-- For unit vectors `x` and `y`, the chord length `‖x - y‖` is at most the angle between them.
This generalises `Complex.norm_sub_le_angle`. -/
theorem norm_sub_le_angle {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖ ≤ angle x y := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  linarith [Real.sin_le (show 0 ≤ angle x y / 2 by linarith [angle_nonneg x y])]

/-- For unit vectors `x` and `y`, the angle between them is at most `π / 2` times the chord length
`‖x - y‖`. This generalises `Complex.angle_le_mul_norm_sub`. -/
theorem angle_le_mul_norm_sub {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ Real.pi / 2 * ‖x - y‖ := by
  have h := Real.mul_le_sin (x := angle x y / 2) (by linarith [angle_nonneg x y])
    (by linarith [angle_le_pi x y])
  have hd : angle x y / Real.pi ≤ Real.sin (angle x y / 2) := by
    convert h using 1
    ring
  have hh := (div_le_iff₀ Real.pi_pos).mp hd
  rw [norm_sub_eq_two_mul_sin hx hy]
  nlinarith

/-- **The angle metric induces the usual topology.** The topology of the angle metric on the unit
sphere is the subspace topology of `Metric.sphere (0 : E) 1`. -/
theorem topology_sphereAngleMetricSpace :
    (sphereAngleMetricSpace E).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (sphere (0 : E) 1)) := by
  apply TopologicalSpace.ext
  funext s
  apply propext
  rw [@Metric.isOpen_iff _ (sphereAngleMetricSpace E).toPseudoMetricSpace, Metric.isOpen_iff]
  constructor
  · intro hs x hx
    obtain ⟨r, hr, hball⟩ := hs x hx
    refine ⟨r / (Real.pi / 2), by positivity, fun y hy ↦ hball ?_⟩
    change angle (y : E) x < r
    have hy' : ‖(y : E) - x‖ < r / (Real.pi / 2) := by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hy
    refine (angle_le_mul_norm_sub (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere x)).trans_lt ?_
    simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < Real.pi / 2)).mp hy'
  · intro hs x hx
    obtain ⟨r, hr, hball⟩ := hs x hx
    refine ⟨r, hr, fun y hy ↦ hball ?_⟩
    have hc := (norm_sub_le_angle (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere x)).trans_lt hy
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hc

/-- A self-map of the unit sphere is an isometry for the angle metric exactly when it preserves
angles. -/
theorem isometry_sphereAngleMetricSpace_iff (f : sphere (0 : E) 1 → sphere (0 : E) 1) :
    @Isometry _ _ (sphereAngleMetricSpace E).toPseudoEMetricSpace
      (sphereAngleMetricSpace E).toPseudoEMetricSpace f ↔
      ∀ x y : sphere (0 : E) 1, angle (f x : E) (f y) = angle (x : E) y := by
  exact @isometry_iff_dist_eq _ _ (sphereAngleMetricSpace E).toPseudoMetricSpace
    (sphereAngleMetricSpace E).toPseudoMetricSpace f

/-! ### Extension of angle-preserving maps -/

private lemma inner_eq_of_angle_eq {f : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hf : ∀ x y : sphere (0 : E) 1, angle (f x : E) (f y) = angle (x : E) y)
    (x y : sphere (0 : E) 1) : ⟪(f x : E), (f y : E)⟫ = ⟪(x : E), (y : E)⟫ := by
  have h := congrArg Real.cos (hf x y)
  simpa [cos_angle] using h

private def sphereOfNeZero (v : E) (hv : v ≠ 0) : sphere (0 : E) 1 :=
  ⟨NormedSpace.normalize v, by simp [NormedSpace.norm_normalize hv]⟩

/-- The radial extension `v ↦ ‖v‖ • f (v / ‖v‖)` of a self-map of the unit sphere (`0` at `0`). -/
private def radialExtension (f : sphere (0 : E) 1 → sphere (0 : E) 1) (v : E) : E := by
  classical
  exact if hv : v = 0 then 0 else ‖v‖ • (f (sphereOfNeZero v hv) : E)

private lemma radialExtension_coe (f : sphere (0 : E) 1 → sphere (0 : E) 1)
    (x : sphere (0 : E) 1) : radialExtension f (x : E) = (f x : E) := by
  have hn : sphereOfNeZero (x : E) (ne_zero_of_mem_unit_sphere x) = x :=
    Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x))
  simp [radialExtension, ne_zero_of_mem_unit_sphere x, hn]

private lemma inner_radialExtension (f : sphere (0 : E) 1 → sphere (0 : E) 1)
    (hf : ∀ x y : sphere (0 : E) 1, ⟪(f x : E), (f y : E)⟫ = ⟪(x : E), (y : E)⟫) (v w : E) :
    ⟪radialExtension f v, radialExtension f w⟫ = ⟪v, w⟫ := by
  by_cases hv : v = 0
  · subst v
    simp [radialExtension]
  by_cases hw : w = 0
  · subst w
    simp [radialExtension]
  simp only [radialExtension, dite_eq_right hv, dite_eq_right hw, real_inner_smul_left,
    real_inner_smul_right, hf]
  change ‖w‖ * (‖v‖ * ⟪NormedSpace.normalize v, NormedSpace.normalize w⟫) = ⟪v, w⟫
  calc
    _ = ⟪‖v‖ • NormedSpace.normalize v, ‖w‖ • NormedSpace.normalize w⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    _ = ⟪v, w⟫ := by simp only [NormedSpace.norm_smul_normalize]

private lemma map_add_of_inner_eq (F : E → E) (hF : ∀ v w, ⟪F v, F w⟫ = ⟪v, w⟫) (v w : E) :
    F (v + w) = F v + F w := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hF]
  ring

private lemma map_smul_of_inner_eq (F : E → E) (hF : ∀ v w, ⟪F v, F w⟫ = ⟪v, w⟫) (r : ℝ) (v : E) :
    F (r • v) = r • F v := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hF]
  ring

/-- A linear isometry of a real inner product space is determined by its values on the unit
sphere. -/
theorem linearIsometry_ext_sphere {F G : E →ₗᵢ[ℝ] E}
    (h : ∀ x : sphere (0 : E) 1, F (x : E) = G (x : E)) : F = G := by
  ext v
  by_cases hv : v = 0
  · subst v
    simp
  calc F v = F (‖v‖ • (sphereOfNeZero v hv : E)) := by
          rw [sphereOfNeZero, Subtype.coe_mk, NormedSpace.norm_smul_normalize]
    _ = ‖v‖ • F (sphereOfNeZero v hv : E) := map_smul _ _ _
    _ = ‖v‖ • G (sphereOfNeZero v hv : E) := by rw [h]
    _ = G v := by
          rw [← map_smul, sphereOfNeZero, Subtype.coe_mk, NormedSpace.norm_smul_normalize]

/-- **Angle-preserving maps of the sphere are linear isometries.** Let `f` be a self-map of the
unit sphere of a real inner product space `E` preserving angles: `angle (f x) (f y) = angle x y`.
Then there is a unique linear isometry `F : E →ₗᵢ[ℝ] E` with `F x = f x` for every `x` on the
sphere. -/
theorem existsUnique_linearIsometry_of_angle_eq (f : sphere (0 : E) 1 → sphere (0 : E) 1)
    (hf : ∀ x y : sphere (0 : E) 1, angle (f x : E) (f y) = angle (x : E) y) :
    ∃! F : E →ₗᵢ[ℝ] E, ∀ x : sphere (0 : E) 1, F (x : E) = (f x : E) := by
  have hi := inner_eq_of_angle_eq hf
  have hF := inner_radialExtension f hi
  let F : E →ₗᵢ[ℝ] E := LinearMap.isometryOfInner
    { toFun := radialExtension f
      map_add' := map_add_of_inner_eq _ hF
      map_smul' := map_smul_of_inner_eq _ hF } hF
  refine ⟨F, radialExtension_coe f, fun G hG ↦ linearIsometry_ext_sphere fun x ↦ ?_⟩
  rw [hG]
  exact (radialExtension_coe f x).symm

/-- **Angle-preserving bijections of the sphere.** Let `f` be a surjective self-map of the unit
sphere of a real inner product space `E` preserving angles. Then there is a unique linear isometric
equivalence `F : E ≃ₗᵢ[ℝ] E` with `F x = f x` for every `x` on the sphere. -/
theorem existsUnique_linearIsometryEquiv_of_angle_eq_of_surjective
    (f : sphere (0 : E) 1 → sphere (0 : E) 1) (hfs : Function.Surjective f)
    (hf : ∀ x y : sphere (0 : E) 1, angle (f x : E) (f y) = angle (x : E) y) :
    ∃! F : E ≃ₗᵢ[ℝ] E, ∀ x : sphere (0 : E) 1, F (x : E) = (f x : E) := by
  obtain ⟨F, hF, huniq⟩ := existsUnique_linearIsometry_of_angle_eq f hf
  have hsurj : Function.Surjective F := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    obtain ⟨y, hy⟩ := hfs (sphereOfNeZero v hv)
    refine ⟨‖v‖ • (y : E), ?_⟩
    rw [map_smul, hF, hy, sphereOfNeZero, Subtype.coe_mk, NormedSpace.norm_smul_normalize]
  refine ⟨LinearIsometryEquiv.ofSurjective F hsurj, hF, fun G hG ↦ ?_⟩
  ext v
  exact congrArg (fun H : E →ₗᵢ[ℝ] E ↦ H v) (huniq G.toLinearIsometry hG)

/-- **Angle-preserving maps of the sphere, finite dimension.** Let `E` be a finite-dimensional real
inner product space and `f` a self-map of its unit sphere preserving angles. Then there is a unique
linear isometric equivalence `F : E ≃ₗᵢ[ℝ] E` with `F x = f x` for every `x` on the sphere. -/
theorem existsUnique_linearIsometryEquiv_of_angle_eq [FiniteDimensional ℝ E]
    (f : sphere (0 : E) 1 → sphere (0 : E) 1)
    (hf : ∀ x y : sphere (0 : E) 1, angle (f x : E) (f y) = angle (x : E) y) :
    ∃! F : E ≃ₗᵢ[ℝ] E, ∀ x : sphere (0 : E) 1, F (x : E) = (f x : E) := by
  obtain ⟨F, hF, huniq⟩ := existsUnique_linearIsometry_of_angle_eq f hf
  refine ⟨F.toLinearIsometryEquiv rfl, hF, fun G hG ↦ ?_⟩
  exact LinearIsometryEquiv.toLinearIsometry_injective (huniq G.toLinearIsometry hG)

/-! ### The isometry group of the angle metric -/

variable (E) in
/-- The group of permutations of the unit sphere of `E` preserving angles, that is, the isometry
group of the angle metric `InnerProductGeometry.sphereAngleMetricSpace E`. -/
def sphereAngleIsometryGroup : Subgroup (Equiv.Perm (sphere (0 : E) 1)) where
  carrier := {f | ∀ x y : sphere (0 : E) 1, angle (f x : E) (f y) = angle (x : E) y}
  one_mem' _ _ := rfl
  mul_mem' hf hg x y := (hf _ _).trans (hg x y)
  inv_mem' {f} hf x y := by simpa using (hf (f.symm x) (f.symm y)).symm

/-- The restriction of a linear isometric equivalence of `E` to the unit sphere, as a permutation
of the sphere preserving angles. -/
def _root_.LinearIsometryEquiv.toSphereAngleIsometryGroup :
    (E ≃ₗᵢ[ℝ] E) →* sphereAngleIsometryGroup E where
  toFun F := ⟨{ toFun x := ⟨F x, by simp⟩
                invFun x := ⟨F.symm x, by simp⟩
                left_inv x := Subtype.ext (F.symm_apply_apply x)
                right_inv x := Subtype.ext (F.apply_symm_apply x) },
    fun x y ↦ F.toLinearIsometry.angle_map (x : E) y⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem _root_.LinearIsometryEquiv.coe_toSphereAngleIsometryGroup_apply (F : E ≃ₗᵢ[ℝ] E)
    (x : sphere (0 : E) 1) :
    (((LinearIsometryEquiv.toSphereAngleIsometryGroup F : sphereAngleIsometryGroup E) :
      Equiv.Perm (sphere (0 : E) 1)) x : E) = F x :=
  rfl

/-- **The isometry group of the sphere is the orthogonal group.** For a real inner product space
`E`, restriction to the unit sphere is an isomorphism from `E ≃ₗᵢ[ℝ] E` onto the group of
angle-preserving permutations of the unit sphere; this is its inverse. -/
def sphereAngleIsometryGroupMulEquiv :
    sphereAngleIsometryGroup E ≃* (E ≃ₗᵢ[ℝ] E) := by
  refine (MulEquiv.ofBijective (LinearIsometryEquiv.toSphereAngleIsometryGroup (E := E))
    ⟨fun F G hFG ↦ ?_, fun f ↦ ?_⟩).symm
  · apply LinearIsometryEquiv.toLinearIsometry_injective
    refine linearIsometry_ext_sphere fun x ↦ ?_
    exact congrArg (fun h : sphereAngleIsometryGroup E ↦
      ((h : Equiv.Perm (sphere (0 : E) 1)) x : E)) hFG
  · obtain ⟨F, hF, -⟩ := existsUnique_linearIsometryEquiv_of_angle_eq_of_surjective
      (fun x ↦ (f : Equiv.Perm (sphere (0 : E) 1)) x)
      (f : Equiv.Perm (sphere (0 : E) 1)).surjective f.property
    exact ⟨F, Subtype.ext (Equiv.ext fun x ↦ Subtype.ext (hF x))⟩

@[simp]
theorem sphereAngleIsometryGroupMulEquiv_toSphereAngleIsometryGroup (F : E ≃ₗᵢ[ℝ] E) :
    sphereAngleIsometryGroupMulEquiv (LinearIsometryEquiv.toSphereAngleIsometryGroup F) = F :=
  MulEquiv.symm_apply_apply _ F

@[simp]
theorem sphereAngleIsometryGroupMulEquiv_apply (f : sphereAngleIsometryGroup E)
    (x : sphere (0 : E) 1) :
    sphereAngleIsometryGroupMulEquiv f (x : E) = ((f : Equiv.Perm (sphere (0 : E) 1)) x : E) := by
  conv_rhs => rw [← (sphereAngleIsometryGroupMulEquiv (E := E)).symm_apply_apply f]
  rfl

end InnerProductGeometry
