/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.EuclideanCross

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import MathlibExt.Geometry.Spherical.SphericalLawOfCosines

/-!
# Spherical trigonometry

A spherical triangle is given by three unit vectors `x`, `y`, `z` of `EuclideanSpace ℝ (Fin 3)`
with positive triple product. Its sides `a`, `b`, `c` are the angles between pairs of vertices,
and its angles `α`, `β`, `γ` are the angles between the tangent directions of the sides at each
vertex. This file proves the laws of spherical trigonometry for them. The law of cosines is
deduced from `MetaMathlibExt.spherical_law_of_cosines_general`
(`MathlibExt/Geometry/Spherical/SphericalLawOfCosines.lean`), applied to the coordinates of the
vertices; the cross product is `EuclideanSpace.cross`.

## Main definitions

* `InnerProductGeometry.sphereTangent` and `InnerProductGeometry.sphericalAngle`: for unit
  vectors, tangent directions of great-circle arcs and, for nonzero tangent directions, the angle
  between two arcs at a common endpoint.
* `InnerProductGeometry.SphericalTriangle`, with sides `a`, `b`, `c`, angles `alpha`, `beta`,
  `gamma`, the cyclic relabelling `cycle`, the polar triangle `polar`, and the relation `Congruent`.

## Main results

* `SphericalTriangle.cos_a_eq_cos_mul_cos_add` (and its forms for `b`, `c`): the law of cosines.
* `SphericalTriangle.cos_alpha_eq_neg_cos_mul_cos_add` (and its forms for `β`, `γ`): the dual law
  of cosines.
* `SphericalTriangle.sin_div_sin_eq`: the law of sines.
* `SphericalTriangle.pi_lt_alpha_add_beta_add_gamma`: the angle sum exceeds `π`.
* `SphericalTriangle.polar_sides`, `polar_angles`, `polar_polar`: polar triangles.
* `SphericalTriangle.formulas_of_gamma_eq_pi_div_two` and
  `SphericalTriangle.tan_formulas_of_gamma_eq_pi_div_two`: right spherical triangles.
* `SphericalTriangle.a_le_b_iff_alpha_le_beta` and `SphericalTriangle.sides_le_iff_angles_le`:
  longer sides face larger angles.
* `SphericalTriangle.sides_eq_iff_angles_eq`: equilateral if and only if equiangular.
* `SphericalTriangle.exists_of_angles`: a triangle with any prescribed non-obtuse angles of sum
  greater than `π`.
* `SphericalTriangle.congruent_iff_angles_eq`: the angles determine a triangle up to congruence.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  3rd ed., Springer, 2019, §2.5 (spherical trigonometry).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open InnerProductGeometry
open scoped RealInnerProductSpace Matrix

local notation "V3" => EuclideanSpace ℝ (Fin 3)

namespace InnerProductGeometry

open EuclideanSpace (cross)

/-- The vector `y - ⟪x, y⟫ • x`, defined for all `x` and `y`. For a unit vector `x` it is the
component of `y` orthogonal to `x`; if moreover `y` is a unit vector with `y ≠ ± x`, it is a
positive multiple of the initial velocity at `x` of the minor great-circle arc from `x` to `y`. (For
`x` not a unit vector it need not be orthogonal to `x`.) -/
def sphereTangent (x y : V3) : V3 := y - ⟪x, y⟫ • x

/-- The angle `angle (sphereTangent x y) (sphereTangent x z)` between the vectors
`sphereTangent x y` and `sphereTangent x z`, defined for all `x`, `y`, `z`. For unit vectors `x`,
`y`, `z` with `y ≠ ± x` and `z ≠ ± x`, so that both tangent directions are nonzero, it is the angle
at `x` of the spherical triangle with vertices `x`, `y`, `z`, between the minor arcs from `x` to `y`
and to `z`. -/
def sphericalAngle (x y z : V3) : ℝ := angle (sphereTangent x y) (sphereTangent x z)

/-- A *spherical triangle*: three unit vectors `x`, `y`, `z` of `EuclideanSpace ℝ (Fin 3)` with
positive triple product `⟪x, y × z⟫ > 0`. The positivity makes the vertices linearly independent
and fixes their labelling as positively oriented. -/
@[ext] structure SphericalTriangle where
  x : V3
  y : V3
  z : V3
  norm_x : ‖x‖ = 1
  norm_y : ‖y‖ = 1
  norm_z : ‖z‖ = 1
  positive : 0 < ⟪x, cross y z⟫

namespace SphericalTriangle

/-- The spherical triangle with the vertices relabelled cyclically: `(y, z, x)`. -/
def cycle (T : SphericalTriangle) : SphericalTriangle where
  x := T.y
  y := T.z
  z := T.x
  norm_x := T.norm_y
  norm_y := T.norm_z
  norm_z := T.norm_x
  positive := by
    rw [← EuclideanSpace.inner_cross_permutation T.x T.y T.z]
    exact T.positive

/-- The side `a = angle y z`, opposite to the vertex `x`. -/
def a (T : SphericalTriangle) : ℝ := angle T.y T.z
/-- The side `b = angle z x`, opposite to the vertex `y`. -/
def b (T : SphericalTriangle) : ℝ := angle T.z T.x
/-- The side `c = angle x y`, opposite to the vertex `z`. -/
def c (T : SphericalTriangle) : ℝ := angle T.x T.y
/-- The angle `α` at the vertex `x`. -/
def alpha (T : SphericalTriangle) : ℝ := sphericalAngle T.x T.y T.z
/-- The angle `β` at the vertex `y`. -/
def beta (T : SphericalTriangle) : ℝ := sphericalAngle T.y T.z T.x
/-- The angle `γ` at the vertex `z`. -/
def gamma (T : SphericalTriangle) : ℝ := sphericalAngle T.z T.x T.y

private lemma inner_tangent (x y z : V3) (hx : ‖x‖ = 1) :
    ⟪sphereTangent x y, sphereTangent x z⟫ = ⟪y, z⟫ - ⟪x, y⟫ * ⟪x, z⟫ := by
  simp only [sphereTangent, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm y x, real_inner_self_eq_norm_sq, hx]
  ring

private lemma norm_tangent (x y : V3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖sphereTangent x y‖ = Real.sin (angle x y) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg _ _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_tangent x y y hx,
    real_inner_self_eq_norm_sq, hy, inner_eq_cos_angle_of_norm_eq_one hx hy]
  nlinarith [Real.sin_sq_add_cos_sq (angle x y)]

private lemma tangent_orthogonal (x y : V3) (hx : ‖x‖ = 1) : ⟪x, sphereTangent x y⟫ = 0 := by
  simp [sphereTangent, inner_sub_right, real_inner_smul_right, hx]

private lemma sphericalAngle_eq_cross_angle (x y z : V3)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    sphericalAngle x y z = angle (cross x y) (cross x z) := by
  unfold sphericalAngle angle
  congr 1
  rw [inner_tangent _ _ _ hx, EuclideanSpace.inner_cross_cross,
    real_inner_self_eq_norm_sq, hx, norm_tangent _ _ hx hy,
    norm_tangent _ _ hx hz, EuclideanSpace.norm_cross, EuclideanSpace.norm_cross, hx, hy, hz]
  simp only [one_pow, one_mul, mul_one, real_inner_comm y x]
  ring

private lemma angle_cross_cross_at (x y z : V3)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    angle (cross z x) (cross x y) = Real.pi - sphericalAngle x y z := by
  rw [← EuclideanSpace.cross_anticomm, angle_neg_left, angle_comm,
    ← sphericalAngle_eq_cross_angle x y z hx hy hz]

/-- The angle between the normals `z × x` and `x × y` of the two sides at `x` is `π - α`, and
cyclically at `y` and `z`. -/
theorem angle_cross_cross (T : SphericalTriangle) :
    angle (cross T.z T.x) (cross T.x T.y) = Real.pi - T.alpha ∧
    angle (cross T.x T.y) (cross T.y T.z) = Real.pi - T.beta ∧
    angle (cross T.y T.z) (cross T.z T.x) = Real.pi - T.gamma := by
  exact ⟨angle_cross_cross_at _ _ _ T.norm_x T.norm_y T.norm_z,
    angle_cross_cross_at _ _ _ T.norm_y T.norm_z T.norm_x,
    angle_cross_cross_at _ _ _ T.norm_z T.norm_x T.norm_y⟩

private lemma sine_product (T : SphericalTriangle) :
    Real.sin T.b * Real.sin T.c * Real.sin T.alpha = ⟪T.x, cross T.y T.z⟫ := by
  have h := congrArg norm (EuclideanSpace.cross_cross_cross_eq_inner_smul T.x T.y T.z)
  rw [EuclideanSpace.norm_cross, EuclideanSpace.norm_cross, EuclideanSpace.norm_cross, T.norm_x,
    T.norm_y, T.norm_z, angle_cross_cross_at _ _ _ T.norm_x T.norm_y T.norm_z, Real.sin_pi_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos T.positive, T.norm_x] at h
  simpa [SphericalTriangle.b, SphericalTriangle.c, SphericalTriangle.alpha] using h

/-- The sines of the three sides and of the three angles of a spherical triangle are positive. -/
theorem sin_pos (T : SphericalTriangle) :
    0 < Real.sin T.a ∧ 0 < Real.sin T.b ∧ 0 < Real.sin T.c ∧
    0 < Real.sin T.alpha ∧ 0 < Real.sin T.beta ∧ 0 < Real.sin T.gamma := by
  have hp := sine_product T
  have hq := sine_product T.cycle
  have hr := sine_product T.cycle.cycle
  have ha : 0 ≤ Real.sin T.a := sin_angle_nonneg _ _
  have hb : 0 ≤ Real.sin T.b := sin_angle_nonneg _ _
  have hc : 0 ≤ Real.sin T.c := sin_angle_nonneg _ _
  have hα : 0 ≤ Real.sin T.alpha := sin_angle_nonneg _ _
  have hβ : 0 ≤ Real.sin T.beta := sin_angle_nonneg _ _
  have hγ : 0 ≤ Real.sin T.gamma := sin_angle_nonneg _ _
  have hp' : 0 < Real.sin T.b * Real.sin T.c * Real.sin T.alpha := by
    rw [hp]; exact T.positive
  have hq' : 0 < Real.sin T.c * Real.sin T.a * Real.sin T.beta := by
    change 0 < Real.sin T.cycle.b * Real.sin T.cycle.c * Real.sin T.cycle.alpha
    rw [hq]; exact T.cycle.positive
  have hr' : 0 < Real.sin T.a * Real.sin T.b * Real.sin T.gamma := by
    change 0 < Real.sin T.cycle.cycle.b * Real.sin T.cycle.cycle.c *
      Real.sin T.cycle.cycle.alpha
    rw [hr]; exact T.cycle.cycle.positive
  have p := (mul_pos_iff.mp hp').resolve_right (by rintro ⟨_, h⟩; linarith)
  have q := (mul_pos_iff.mp hq').resolve_right (by rintro ⟨_, h⟩; linarith)
  have r := (mul_pos_iff.mp hr').resolve_right (by rintro ⟨_, h⟩; linarith)
  have p₁ := (mul_pos_iff.mp p.1).resolve_right (by rintro ⟨h, _⟩; linarith)
  have q₁ := (mul_pos_iff.mp q.1).resolve_right (by rintro ⟨h, _⟩; linarith)
  exact ⟨q₁.2, p₁.1, p₁.2, p.2, q.2, r.2⟩

private lemma sum_ofLp_mul_ofLp (u v : V3) :
    ∑ i, WithLp.ofLp u i * WithLp.ofLp v i = ⟪u, v⟫ := by
  rw [EuclideanSpace.inner_eq_ofLp_dotProduct, dotProduct]

private lemma side_mem_Ioo {x y : V3} (h : 0 < Real.sin (angle x y)) :
    0 < angle x y ∧ angle x y < Real.pi := by
  refine ⟨(angle_nonneg x y).lt_of_ne fun h0 ↦ ?_, (angle_le_pi x y).lt_of_ne fun hpi ↦ ?_⟩
  · rw [← h0, Real.sin_zero] at h
    exact lt_irrefl _ h
  · rw [hpi, Real.sin_pi] at h
    exact lt_irrefl _ h

private lemma ofLp_tangent (x y : V3) :
    (fun i ↦ WithLp.ofLp y i - (∑ j, WithLp.ofLp y j * WithLp.ofLp x j) * WithLp.ofLp x i) =
      WithLp.ofLp (sphereTangent x y) := by
  ext i
  simp [sphereTangent, sum_ofLp_mul_ofLp, real_inner_comm]

/-- **Spherical law of cosines.** In a spherical triangle,
`cos c = cos a cos b + sin a sin b cos γ`. -/
theorem cos_c_eq_cos_mul_cos_add (T : SphericalTriangle) :
    Real.cos T.c =
      Real.cos T.a * Real.cos T.b + Real.sin T.a * Real.sin T.b * Real.cos T.gamma := by
  -- apply `MetaMathlibExt.spherical_law_of_cosines_general` to the coordinates of the vertices
  obtain ⟨sa, sb, -⟩ := sin_pos T
  have hu : ∀ p : V3, ‖p‖ = 1 → ∑ i, WithLp.ofLp p i * WithLp.ofLp p i = 1 := fun p hp ↦ by
    rw [sum_ofLp_mul_ofLp, real_inner_self_eq_norm_sq, hp, one_pow]
  have hsq : ∀ p q : V3, Real.sqrt (∑ i, (WithLp.ofLp q i - (∑ j, WithLp.ofLp q j *
      WithLp.ofLp p j) * WithLp.ofLp p i) * (WithLp.ofLp q i - (∑ j, WithLp.ofLp q j *
      WithLp.ofLp p j) * WithLp.ofLp p i)) = ‖sphereTangent p q‖ := fun p q ↦ by
    have e : ∀ i, WithLp.ofLp q i - (∑ j, WithLp.ofLp q j * WithLp.ofLp p j) * WithLp.ofLp p i =
        WithLp.ofLp (sphereTangent p q) i := fun i ↦ congrFun (ofLp_tangent p q) i
    simp only [e]
    rw [sum_ofLp_mul_ofLp, real_inner_self_eq_norm_sq]
    exact Real.sqrt_sq (norm_nonneg _)
  refine MetaMathlibExt.spherical_law_of_cosines_general T.a T.b T.c T.gamma (WithLp.ofLp T.x)
    (WithLp.ofLp T.y) (WithLp.ofLp T.z) (side_mem_Ioo sa) (side_mem_Ioo sb) (hu _ T.norm_x)
    (hu _ T.norm_y) (hu _ T.norm_z) ?_ ?_ ?_ ?_
  · rw [sum_ofLp_mul_ofLp, inner_eq_cos_angle_of_norm_eq_one T.norm_y T.norm_z]
    rfl
  · rw [sum_ofLp_mul_ofLp, inner_eq_cos_angle_of_norm_eq_one T.norm_x T.norm_z, angle_comm]
    rfl
  · rw [sum_ofLp_mul_ofLp, inner_eq_cos_angle_of_norm_eq_one T.norm_x T.norm_y]
    rfl
  · rw [hsq, hsq, sum_ofLp_mul_ofLp, sum_ofLp_mul_ofLp, sum_ofLp_mul_ofLp, gamma, sphericalAngle,
      cos_angle, inner_tangent _ _ _ T.norm_z, real_inner_comm T.x T.z, real_inner_comm T.y T.z]

/-- **Spherical law of sines.** In a spherical triangle,
`sin a / sin α = sin b / sin β = sin c / sin γ`. -/
theorem sin_div_sin_eq (T : SphericalTriangle) :
    Real.sin T.a / Real.sin T.alpha = Real.sin T.b / Real.sin T.beta ∧
    Real.sin T.b / Real.sin T.beta = Real.sin T.c / Real.sin T.gamma := by
  obtain ⟨ha, hb, hc, hα, hβ, hγ⟩ := sin_pos T
  have hp := sine_product T
  have hq := sine_product T.cycle
  have hr := sine_product T.cycle.cycle
  change Real.sin T.c * Real.sin T.a * Real.sin T.beta = ⟪T.y, cross T.z T.x⟫ at hq
  change Real.sin T.a * Real.sin T.b * Real.sin T.gamma = ⟪T.z, cross T.x T.y⟫ at hr
  rw [← EuclideanSpace.inner_cross_permutation T.x T.y T.z] at hq
  rw [EuclideanSpace.inner_cross_permutation T.z T.x T.y] at hr
  constructor
  · apply (div_eq_div_iff (ne_of_gt hα) (ne_of_gt hβ)).mpr
    nlinarith [mul_left_cancel₀ (ne_of_gt hc) (show
      Real.sin T.c * (Real.sin T.a * Real.sin T.beta) =
      Real.sin T.c * (Real.sin T.b * Real.sin T.alpha) by nlinarith [hp, hq])]
  · apply (div_eq_div_iff (ne_of_gt hβ) (ne_of_gt hγ)).mpr
    have : Real.sin T.a * (Real.sin T.b * Real.sin T.gamma) =
        Real.sin T.a * (Real.sin T.c * Real.sin T.beta) := by nlinarith [hq, hr]
    exact mul_left_cancel₀ (ne_of_gt ha) this

private theorem cos_gamma_eq_div (T : SphericalTriangle) :
    Real.cos T.gamma = (Real.cos T.c - Real.cos T.a * Real.cos T.b) /
      (Real.sin T.a * Real.sin T.b) := by
  obtain ⟨sa, sb, -⟩ := sin_pos T
  rw [eq_div_iff (mul_pos sa sb).ne', cos_c_eq_cos_mul_cos_add T]
  ring

private lemma strict_angle_triangle (x y z : V3) (h : ⟪x, cross y z⟫ ≠ 0) :
    angle x z < angle x y + angle y z := by
  have hy : y ≠ 0 := by
    intro hz
    subst y
    simp at h
  have hnotpi : angle x z ≠ Real.pi := by
    intro hp
    obtain ⟨_, r, _, rfl⟩ := angle_eq_pi_iff.mp hp
    rw [map_smul, real_inner_smul_right, EuclideanSpace.inner_cross_self] at h
    simp at h
  apply lt_of_le_of_ne (angle_le_angle_add_angle x y z)
  intro heq
  obtain hp | hs := (angle_eq_angle_add_angle_iff hy).mp heq
  · exact hnotpi hp
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hs
    simp only [NNReal.smul_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      EuclideanSpace.cross_self, smul_zero, add_zero, real_inner_smul_right,
      EuclideanSpace.inner_self_cross, mul_zero] at h
    exact h rfl

/-- **Angle sum.** The angles of a spherical triangle add up to more than `π`. -/
theorem pi_lt_alpha_add_beta_add_gamma (T : SphericalTriangle) :
    Real.pi < T.alpha + T.beta + T.gamma := by
  have hdet :
      ⟪cross T.x T.y, cross (cross T.z T.y) (cross T.z T.x)⟫ =
        -⟪T.x, cross T.y T.z⟫ ^ 2 := by
    rw [← EuclideanSpace.inner_cross_permutation, real_inner_comm,
      EuclideanSpace.cross_cross_eq_smul_sub_smul,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_cross_self, zero_mul, sub_zero, ← EuclideanSpace.cross_anticomm T.y T.z,
      inner_neg_right, ← EuclideanSpace.inner_cross_permutation T.x T.y T.z]
    ring
  have hne :
      ⟪cross T.x T.y, cross (cross T.z T.y) (cross T.z T.x)⟫ ≠ 0 := by
    rw [hdet]
    exact neg_ne_zero.mpr (pow_ne_zero _ (ne_of_gt T.positive))
  have hi := strict_angle_triangle (cross T.x T.y) (cross T.z T.y)
    (cross T.z T.x) hne
  have h₁ := (angle_cross_cross T).1
  have h₂ := (angle_cross_cross T).2.1
  have h₃ : angle (cross T.z T.y) (cross T.z T.x) = T.gamma := by
    rw [angle_comm]
    exact (sphericalAngle_eq_cross_angle _ _ _ T.norm_z T.norm_x T.norm_y).symm
  have h₄ : angle (cross T.x T.y) (cross T.z T.y) = T.beta := by
    rw [← EuclideanSpace.cross_anticomm T.y T.z, angle_neg_right, h₂]
    ring
  rw [angle_comm (cross T.x T.y) (cross T.z T.x), h₁, h₄, h₃] at hi
  linarith

/-- The normals `y × z`, `z × x` and `x × y` of the sides of a spherical triangle are nonzero. -/
theorem cross_ne_zero (T : SphericalTriangle) :
    cross T.y T.z ≠ 0 ∧ cross T.z T.x ≠ 0 ∧ cross T.x T.y ≠ 0 := by
  obtain ⟨ha, hb, hc, _⟩ := sin_pos T
  have h₁ : 0 < ‖cross T.y T.z‖ := by
    simpa [EuclideanSpace.norm_cross, T.norm_y, T.norm_z, SphericalTriangle.a] using ha
  have h₂ : 0 < ‖cross T.z T.x‖ := by
    simpa [EuclideanSpace.norm_cross, T.norm_z, T.norm_x, SphericalTriangle.b] using hb
  have h₃ : 0 < ‖cross T.x T.y‖ := by
    simpa [EuclideanSpace.norm_cross, T.norm_x, T.norm_y, SphericalTriangle.c] using hc
  exact ⟨norm_pos_iff.mp h₁, norm_pos_iff.mp h₂, norm_pos_iff.mp h₃⟩

/-- The *polar triangle*, with vertices the unit normals `y × z / ‖y × z‖`, `z × x / ‖z × x‖` and
`x × y / ‖x × y‖`. -/
def polar (T : SphericalTriangle) : SphericalTriangle where
  x := NormedSpace.normalize (cross T.y T.z)
  y := NormedSpace.normalize (cross T.z T.x)
  z := NormedSpace.normalize (cross T.x T.y)
  norm_x := NormedSpace.norm_normalize_eq_one_iff.mpr (cross_ne_zero T).1
  norm_y := NormedSpace.norm_normalize_eq_one_iff.mpr (cross_ne_zero T).2.1
  norm_z := NormedSpace.norm_normalize_eq_one_iff.mpr (cross_ne_zero T).2.2
  positive := by
    simp only [NormedSpace.normalize, map_smul, LinearMap.smul_apply,
      EuclideanSpace.cross_cross_cross_eq_inner_smul, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (cross T.y T.z) T.x]
    have hx := norm_pos_iff.mpr (cross_ne_zero T).1
    have hy := norm_pos_iff.mpr (cross_ne_zero T).2.1
    have hz := norm_pos_iff.mpr (cross_ne_zero T).2.2
    have hp := T.positive
    have hp' : 0 < ⟪cross T.y T.z, T.x⟫ := by rwa [real_inner_comm]
    positivity

/-- The sides of the polar triangle are `π - α`, `π - β` and `π - γ`. -/
theorem polar_sides (T : SphericalTriangle) :
    T.polar.a = Real.pi - T.alpha ∧ T.polar.b = Real.pi - T.beta ∧
    T.polar.c = Real.pi - T.gamma := by
  simpa only [SphericalTriangle.polar, SphericalTriangle.a, SphericalTriangle.b,
    SphericalTriangle.c, angle_normalize_left, angle_normalize_right]
    using angle_cross_cross T

private lemma normalize_pos_smul (r : ℝ) (x : V3) (hr : 0 < r) (hx : ‖x‖ = 1) :
    NormedSpace.normalize (r • x) = x := by
  simp [NormedSpace.normalize, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx,
    smul_smul, ne_of_gt hr]

private lemma polar_normal (T : SphericalTriangle) :
    NormedSpace.normalize (cross T.polar.y T.polar.z) = T.x := by
  change NormedSpace.normalize
    (cross (NormedSpace.normalize (cross T.z T.x))
      (NormedSpace.normalize (cross T.x T.y))) = T.x
  change NormedSpace.normalize
    (cross (‖cross T.z T.x‖⁻¹ • cross T.z T.x)
      (‖cross T.x T.y‖⁻¹ • cross T.x T.y)) = T.x
  rw [LinearMap.map_smul₂, map_smul, EuclideanSpace.cross_cross_cross_eq_inner_smul,
      smul_smul, smul_smul]
  apply normalize_pos_smul _ _ _ T.norm_x
  exact mul_pos
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (cross_ne_zero T).2.1))
      (inv_pos.mpr (norm_pos_iff.mpr (cross_ne_zero T).2.2))) T.positive

/-- The polar triangle of the polar triangle is the original triangle. -/
theorem polar_polar (T : SphericalTriangle) : T.polar.polar = T := by
  have hx := polar_normal T
  have hy := polar_normal T.cycle
  have hz := polar_normal T.cycle.cycle
  apply SphericalTriangle.ext
  · exact hx
  · exact hy
  · exact hz

/-- The angles of the polar triangle are `π - a`, `π - b` and `π - c`. -/
theorem polar_angles (T : SphericalTriangle) :
    T.polar.alpha = Real.pi - T.a ∧ T.polar.beta = Real.pi - T.b ∧
    T.polar.gamma = Real.pi - T.c := by
  have h := polar_sides T.polar
  rw [polar_polar] at h
  constructor
  · linarith [h.1]
  constructor
  · linarith [h.2.1]
  · linarith [h.2.2]

private theorem cos_c_eq_div_of_angles (T : SphericalTriangle) :
    Real.cos T.c = (Real.cos T.alpha * Real.cos T.beta + Real.cos T.gamma) /
      (Real.sin T.alpha * Real.sin T.beta) := by
  have h := cos_gamma_eq_div T.polar
  rw [(polar_sides T).1, (polar_sides T).2.1, (polar_sides T).2.2,
    (polar_angles T).2.2, Real.cos_pi_sub, Real.cos_pi_sub, Real.cos_pi_sub,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_sub] at h
  convert congrArg Neg.neg h using 1 <;> ring

private theorem law_of_cosines (T : SphericalTriangle) :
    Real.cos T.a = Real.cos T.b * Real.cos T.c +
      Real.sin T.b * Real.sin T.c * Real.cos T.alpha ∧
    Real.cos T.b = Real.cos T.a * Real.cos T.c +
      Real.sin T.a * Real.sin T.c * Real.cos T.beta ∧
    Real.cos T.c = Real.cos T.a * Real.cos T.b +
      Real.sin T.a * Real.sin T.b * Real.cos T.gamma := by
  have hc := cos_gamma_eq_div T
  have ha := cos_gamma_eq_div T.cycle
  have hb := cos_gamma_eq_div T.cycle.cycle
  change Real.cos T.alpha = (Real.cos T.a - Real.cos T.b * Real.cos T.c) /
    (Real.sin T.b * Real.sin T.c) at ha
  change Real.cos T.beta = (Real.cos T.b - Real.cos T.c * Real.cos T.a) /
    (Real.sin T.c * Real.sin T.a) at hb
  obtain ⟨sa, sb, sc, _⟩ := sin_pos T
  have hc' := (eq_div_iff (mul_ne_zero (ne_of_gt sa) (ne_of_gt sb))).mp hc
  have ha' := (eq_div_iff (mul_ne_zero (ne_of_gt sb) (ne_of_gt sc))).mp ha
  have hb' := (eq_div_iff (mul_ne_zero (ne_of_gt sc) (ne_of_gt sa))).mp hb
  exact ⟨by nlinarith [ha'], by nlinarith [hb'], by nlinarith [hc']⟩

private theorem dual_law_of_cosines (T : SphericalTriangle) :
    Real.cos T.alpha = -Real.cos T.beta * Real.cos T.gamma +
      Real.sin T.beta * Real.sin T.gamma * Real.cos T.a ∧
    Real.cos T.beta = -Real.cos T.alpha * Real.cos T.gamma +
      Real.sin T.alpha * Real.sin T.gamma * Real.cos T.b ∧
    Real.cos T.gamma = -Real.cos T.alpha * Real.cos T.beta +
      Real.sin T.alpha * Real.sin T.beta * Real.cos T.c := by
  have hc := cos_c_eq_div_of_angles T
  have ha := cos_c_eq_div_of_angles T.cycle
  have hb := cos_c_eq_div_of_angles T.cycle.cycle
  change Real.cos T.a = (Real.cos T.beta * Real.cos T.gamma + Real.cos T.alpha) /
    (Real.sin T.beta * Real.sin T.gamma) at ha
  change Real.cos T.b = (Real.cos T.gamma * Real.cos T.alpha + Real.cos T.beta) /
    (Real.sin T.gamma * Real.sin T.alpha) at hb
  obtain ⟨_, _, _, sa, sb, sc⟩ := sin_pos T
  have hc' := (eq_div_iff (mul_ne_zero (ne_of_gt sa) (ne_of_gt sb))).mp hc
  have ha' := (eq_div_iff (mul_ne_zero (ne_of_gt sb) (ne_of_gt sc))).mp ha
  have hb' := (eq_div_iff (mul_ne_zero (ne_of_gt sc) (ne_of_gt sa))).mp hb
  exact ⟨by nlinarith [ha'], by nlinarith [hb'], by nlinarith [hc']⟩

/-- **Spherical law of cosines** at the vertex `x`: `cos a = cos b cos c + sin b sin c cos α`. -/
theorem cos_a_eq_cos_mul_cos_add (T : SphericalTriangle) :
    Real.cos T.a =
      Real.cos T.b * Real.cos T.c + Real.sin T.b * Real.sin T.c * Real.cos T.alpha :=
  (law_of_cosines T).1

/-- **Spherical law of cosines** at the vertex `y`: `cos b = cos a cos c + sin a sin c cos β`. -/
theorem cos_b_eq_cos_mul_cos_add (T : SphericalTriangle) :
    Real.cos T.b =
      Real.cos T.a * Real.cos T.c + Real.sin T.a * Real.sin T.c * Real.cos T.beta :=
  (law_of_cosines T).2.1

/-- **Dual spherical law of cosines** at the vertex `x`:
`cos α = -cos β cos γ + sin β sin γ cos a`. -/
theorem cos_alpha_eq_neg_cos_mul_cos_add (T : SphericalTriangle) :
    Real.cos T.alpha =
      -Real.cos T.beta * Real.cos T.gamma + Real.sin T.beta * Real.sin T.gamma * Real.cos T.a :=
  (dual_law_of_cosines T).1

/-- **Dual spherical law of cosines** at the vertex `y`:
`cos β = -cos α cos γ + sin α sin γ cos b`. -/
theorem cos_beta_eq_neg_cos_mul_cos_add (T : SphericalTriangle) :
    Real.cos T.beta =
      -Real.cos T.alpha * Real.cos T.gamma + Real.sin T.alpha * Real.sin T.gamma * Real.cos T.b :=
  (dual_law_of_cosines T).2.1

/-- **Dual spherical law of cosines** at the vertex `z`:
`cos γ = -cos α cos β + sin α sin β cos c`. -/
theorem cos_gamma_eq_neg_cos_mul_cos_add (T : SphericalTriangle) :
    Real.cos T.gamma =
      -Real.cos T.alpha * Real.cos T.beta + Real.sin T.alpha * Real.sin T.beta * Real.cos T.c :=
  (dual_law_of_cosines T).2.2

/-- **Right spherical triangles.** If `γ = π / 2`, then `cos c = cos a cos b`,
`cos c = cot α cot β`, `sin a = sin c sin α`, `sin b = sin c sin β`, `cos α = cos a sin β` and
`cos β = cos b sin α`. -/
theorem formulas_of_gamma_eq_pi_div_two (T : SphericalTriangle) (hr : T.gamma = Real.pi / 2) :
    Real.cos T.c = Real.cos T.a * Real.cos T.b ∧
    Real.cos T.c = Real.cot T.alpha * Real.cot T.beta ∧
    Real.sin T.a = Real.sin T.c * Real.sin T.alpha ∧
    Real.sin T.b = Real.sin T.c * Real.sin T.beta ∧
    Real.cos T.alpha = Real.cos T.a * Real.sin T.beta ∧
    Real.cos T.beta = Real.cos T.b * Real.sin T.alpha := by
  have h₁ := law_of_cosines T
  have h₂ := dual_law_of_cosines T
  have hs := sin_div_sin_eq T
  have hcos := cos_c_eq_div_of_angles T
  obtain ⟨sa, sb, sc, sα, sβ, sγ⟩ := sin_pos T
  have hsa : Real.sin T.a / Real.sin T.alpha = Real.sin T.c := by
    have h := hs.1.trans hs.2
    simpa [hr] using h
  have hsb : Real.sin T.b / Real.sin T.beta = Real.sin T.c := by
    simpa [hr] using hs.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hr] using h₁.2.2
  · simpa [hr, Real.cot_eq_cos_div_sin, div_mul_div_comm] using hcos
  · exact (div_eq_iff (ne_of_gt sα)).mp hsa
  · exact (div_eq_iff (ne_of_gt sβ)).mp hsb
  · simpa [hr, mul_comm] using h₂.1
  · simpa [hr, mul_comm] using h₂.2.1

/-- **Right spherical triangles, tangent formulas.** If `γ = π / 2`, then `cos α = tan b cot c` and
`sin a = tan b cot β` when `cos b ≠ 0`, and `cos β = tan a cot c` and `sin b = tan a cot α` when
`cos a ≠ 0`. -/
theorem tan_formulas_of_gamma_eq_pi_div_two (T : SphericalTriangle) (hr : T.gamma = Real.pi / 2) :
    (Real.cos T.b ≠ 0 → Real.cos T.alpha = Real.tan T.b * Real.cot T.c ∧
      Real.sin T.a = Real.tan T.b * Real.cot T.beta) ∧
    (Real.cos T.a ≠ 0 → Real.cos T.beta = Real.tan T.a * Real.cot T.c ∧
      Real.sin T.b = Real.tan T.a * Real.cot T.alpha) := by
  obtain ⟨hcos, _, hsa, hsb, hα, hβ⟩ := formulas_of_gamma_eq_pi_div_two T hr
  obtain ⟨sa, sb, sc, sα, sβ, _⟩ := sin_pos T
  simp only [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
  refine ⟨fun hb ↦ ⟨?_, ?_⟩, fun ha ↦ ⟨?_, ?_⟩⟩
  · rw [hsb, hcos]
    field_simp
    nlinarith [hα]
  · rw [hsb, hβ, hsa]
    field_simp
  · rw [hsa, hcos]
    field_simp
    nlinarith [hβ]
  · rw [hsa, hα, hsb]
    field_simp

private lemma side_mem_Icc (x y : V3) : angle x y ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨angle_nonneg _ _, angle_le_pi _ _⟩

private lemma sphericalAngle_mem_Icc (x y z : V3) :
    sphericalAngle x y z ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨angle_nonneg _ _, angle_le_pi _ _⟩

private lemma nonobtuse_iff_cos_nonneg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    t ≤ Real.pi / 2 ↔ 0 ≤ Real.cos t := by
  have hp : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  simpa using (Real.strictAntiOn_cos.le_iff_ge hp ht).symm

private lemma acute_iff_cos_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    t < Real.pi / 2 ↔ 0 < Real.cos t := by
  have hp : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  simpa using (Real.strictAntiOn_cos.lt_iff_gt hp ht).symm

/-- If no angle of a spherical triangle is obtuse, then no side exceeds `π / 2`. -/
theorem sides_le_pi_div_two_of_angles_le_pi_div_two (T : SphericalTriangle)
    (hα : T.alpha ≤ Real.pi / 2) (hβ : T.beta ≤ Real.pi / 2)
    (hγ : T.gamma ≤ Real.pi / 2) :
    T.a ≤ Real.pi / 2 ∧ T.b ≤ Real.pi / 2 ∧ T.c ≤ Real.pi / 2 := by
  have cα := (nonobtuse_iff_cos_nonneg _ (sphericalAngle_mem_Icc _ _ _)).mp hα
  have cβ := (nonobtuse_iff_cos_nonneg _ (sphericalAngle_mem_Icc _ _ _)).mp hβ
  have cγ := (nonobtuse_iff_cos_nonneg _ (sphericalAngle_mem_Icc _ _ _)).mp hγ
  change 0 ≤ Real.cos T.alpha at cα
  change 0 ≤ Real.cos T.beta at cβ
  change 0 ≤ Real.cos T.gamma at cγ
  have h := dual_law_of_cosines T
  obtain ⟨_, _, _, sα, sβ, sγ⟩ := sin_pos T
  have ca : 0 ≤ Real.cos T.a := by
    by_contra hn
    have := mul_neg_of_pos_of_neg (mul_pos sβ sγ) (lt_of_not_ge hn)
    nlinarith [h.1, mul_nonneg cβ cγ]
  have cb : 0 ≤ Real.cos T.b := by
    by_contra hn
    have := mul_neg_of_pos_of_neg (mul_pos sα sγ) (lt_of_not_ge hn)
    nlinarith [h.2.1, mul_nonneg cα cγ]
  have cc : 0 ≤ Real.cos T.c := by
    by_contra hn
    have := mul_neg_of_pos_of_neg (mul_pos sα sβ) (lt_of_not_ge hn)
    nlinarith [h.2.2, mul_nonneg cα cβ]
  exact ⟨(nonobtuse_iff_cos_nonneg _ (side_mem_Icc _ _)).mpr ca,
    (nonobtuse_iff_cos_nonneg _ (side_mem_Icc _ _)).mpr cb,
    (nonobtuse_iff_cos_nonneg _ (side_mem_Icc _ _)).mpr cc⟩

/-- `(cos α - cos β) sin a sin b sin c = sin (a - b) (cos (a + b) - cos c)`, from the law of
cosines at the vertices `x` and `y`. -/
private lemma cos_alpha_sub_cos_beta (T : SphericalTriangle) :
    (Real.cos T.alpha - Real.cos T.beta) * (Real.sin T.a * Real.sin T.b * Real.sin T.c) =
      Real.sin (T.a - T.b) * (Real.cos (T.a + T.b) - Real.cos T.c) := by
  obtain ⟨sa, sb, sc, -⟩ := sin_pos T
  have ca := cos_gamma_eq_div T.cycle
  have cb := cos_gamma_eq_div T.cycle.cycle
  change Real.cos T.alpha = (Real.cos T.a - Real.cos T.b * Real.cos T.c) /
    (Real.sin T.b * Real.sin T.c) at ca
  change Real.cos T.beta = (Real.cos T.b - Real.cos T.c * Real.cos T.a) /
    (Real.sin T.c * Real.sin T.a) at cb
  have hα : Real.cos T.alpha * (Real.sin T.b * Real.sin T.c) =
      Real.cos T.a - Real.cos T.b * Real.cos T.c := by
    rw [ca]; field_simp
  have hβ : Real.cos T.beta * (Real.sin T.c * Real.sin T.a) =
      Real.cos T.b - Real.cos T.c * Real.cos T.a := by
    rw [cb]; field_simp
  rw [Real.sin_sub, Real.cos_add]
  linear_combination Real.sin T.a * hα - Real.sin T.b * hβ -
    Real.sin T.a * Real.cos T.a * Real.sin_sq_add_cos_sq T.b +
    Real.sin T.b * Real.cos T.b * Real.sin_sq_add_cos_sq T.a

/-- `cos (a + b) < cos c`, since `c < a + b` and `a + b + c < 2π`. -/
private lemma cos_add_lt_cos (T : SphericalTriangle) :
    Real.cos (T.a + T.b) < Real.cos T.c := by
  obtain ⟨sa, sb, sc, -⟩ := sin_pos T
  have ha0 : 0 < T.a := (side_mem_Ioo sa).1
  have haπ : T.a < Real.pi := (side_mem_Ioo sa).2
  have hb0 : 0 < T.b := (side_mem_Ioo sb).1
  have hbπ : T.b < Real.pi := (side_mem_Ioo sb).2
  have hc0 : 0 < T.c := (side_mem_Ioo sc).1
  have hcπ : T.c < Real.pi := (side_mem_Ioo sc).2
  have htri := strict_angle_triangle T.x T.z T.y (by
    rw [← EuclideanSpace.cross_anticomm T.y T.z, inner_neg_right]
    exact neg_ne_zero.mpr T.positive.ne')
  have h1 : angle T.x T.z = T.b := angle_comm _ _
  have h2 : angle T.z T.y = T.a := angle_comm _ _
  have h3 : angle T.x T.y = T.c := rfl
  rw [h1, h2, h3] at htri
  have hsum : T.a + T.b + T.c < 2 * Real.pi := by
    have h := pi_lt_alpha_add_beta_add_gamma T.polar
    obtain ⟨p1, p2, p3⟩ := polar_angles T
    linarith
  have hs1 : 0 < Real.sin ((T.a + T.b + T.c) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin ((T.a + T.b - T.c) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h := Real.cos_sub_cos (T.a + T.b) T.c
  nlinarith [mul_pos hs1 hs2]

/-- **The longer side faces the larger angle.** In a spherical triangle, `a ≤ b` if and only if
`α ≤ β`. -/
theorem a_le_b_iff_alpha_le_beta (T : SphericalTriangle) : T.a ≤ T.b ↔ T.alpha ≤ T.beta := by
  obtain ⟨sa, sb, sc, -⟩ := sin_pos T
  have ha0 : 0 < T.a := (side_mem_Ioo sa).1
  have haπ : T.a < Real.pi := (side_mem_Ioo sa).2
  have hb0 : 0 < T.b := (side_mem_Ioo sb).1
  have hbπ : T.b < Real.pi := (side_mem_Ioo sb).2
  have key := cos_alpha_sub_cos_beta T
  have hlt := cos_add_lt_cos T
  have hp : 0 < Real.sin T.a * Real.sin T.b * Real.sin T.c := by positivity
  have hcos : T.alpha ≤ T.beta ↔ Real.cos T.beta ≤ Real.cos T.alpha :=
    (Real.strictAntiOn_cos.le_iff_ge (sphericalAngle_mem_Icc _ _ _)
      (sphericalAngle_mem_Icc _ _ _)).symm
  rw [hcos]
  constructor
  · intro hab
    have hs : Real.sin (T.a - T.b) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have h1 : 0 ≤ Real.sin (T.a - T.b) * (Real.cos (T.a + T.b) - Real.cos T.c) :=
      mul_nonneg_of_nonpos_of_nonpos hs (by linarith)
    rw [← key] at h1
    nlinarith
  · intro hc
    by_contra hab
    have hs : 0 < Real.sin (T.a - T.b) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1 : Real.sin (T.a - T.b) * (Real.cos (T.a + T.b) - Real.cos T.c) < 0 :=
      mul_neg_of_pos_of_neg hs (by linarith)
    rw [← key] at h1
    nlinarith

/-- In a spherical triangle, the sides and the angles are in the same order: `a ≤ b ≤ c` if and
only if `α ≤ β ≤ γ`. -/
theorem sides_le_iff_angles_le (T : SphericalTriangle) :
    (T.a ≤ T.b ∧ T.b ≤ T.c) ↔ (T.alpha ≤ T.beta ∧ T.beta ≤ T.gamma) :=
  and_congr (a_le_b_iff_alpha_le_beta T) (a_le_b_iff_alpha_le_beta T.cycle)

/-- If `γ = π / 2`, then `α` and `β` are both acute if and only if the three sides are all less
than `π / 2`. -/
theorem angles_lt_iff_sides_lt_of_gamma_eq_pi_div_two (T : SphericalTriangle)
    (hr : T.gamma = Real.pi / 2) :
    (T.alpha < Real.pi / 2 ∧ T.beta < Real.pi / 2) ↔
      (T.a < Real.pi / 2 ∧ T.b < Real.pi / 2 ∧ T.c < Real.pi / 2) := by
  obtain ⟨hcos, hcot, _, _, hα, hβ⟩ := formulas_of_gamma_eq_pi_div_two T hr
  obtain ⟨_, _, _, sα, sβ, _⟩ := sin_pos T
  rw [acute_iff_cos_pos T.alpha (sphericalAngle_mem_Icc _ _ _),
    acute_iff_cos_pos T.beta (sphericalAngle_mem_Icc _ _ _),
    acute_iff_cos_pos T.a (side_mem_Icc _ _), acute_iff_cos_pos T.b (side_mem_Icc _ _),
    acute_iff_cos_pos T.c (side_mem_Icc _ _)]
  constructor
  · rintro ⟨cα, cβ⟩
    have ca : 0 < Real.cos T.a := by
      rw [hα] at cα
      exact (mul_pos_iff.mp cα).resolve_right (by rintro ⟨_, h⟩; linarith) |>.1
    have cb : 0 < Real.cos T.b := by
      rw [hβ] at cβ
      exact (mul_pos_iff.mp cβ).resolve_right (by rintro ⟨_, h⟩; linarith) |>.1
    exact ⟨ca, cb, by rw [hcos]; exact mul_pos ca cb⟩
  · rintro ⟨ca, cb, _⟩
    exact ⟨by rw [hα]; exact mul_pos ca sβ, by rw [hβ]; exact mul_pos cb sα⟩

/-- A spherical triangle is equilateral if and only if it is equiangular. -/
theorem sides_eq_iff_angles_eq (T : SphericalTriangle) :
    (T.a = T.b ∧ T.b = T.c) ↔ (T.alpha = T.beta ∧ T.beta = T.gamma) := by
  have ca := cos_gamma_eq_div T.cycle
  have cb := cos_gamma_eq_div T.cycle.cycle
  have cc := cos_gamma_eq_div T
  change Real.cos T.alpha = (Real.cos T.a - Real.cos T.b * Real.cos T.c) /
    (Real.sin T.b * Real.sin T.c) at ca
  change Real.cos T.beta = (Real.cos T.b - Real.cos T.c * Real.cos T.a) /
    (Real.sin T.c * Real.sin T.a) at cb
  have sa := cos_c_eq_div_of_angles T.cycle
  have sb := cos_c_eq_div_of_angles T.cycle.cycle
  have sc := cos_c_eq_div_of_angles T
  change Real.cos T.a = (Real.cos T.beta * Real.cos T.gamma + Real.cos T.alpha) /
    (Real.sin T.beta * Real.sin T.gamma) at sa
  change Real.cos T.b = (Real.cos T.gamma * Real.cos T.alpha + Real.cos T.beta) /
    (Real.sin T.gamma * Real.sin T.alpha) at sb
  constructor
  · rintro ⟨hab, hbc⟩
    rw [hab, hbc] at ca cb cc
    exact ⟨Real.injOn_cos (sphericalAngle_mem_Icc _ _ _) (sphericalAngle_mem_Icc _ _ _)
      (ca.trans cb.symm),
      Real.injOn_cos (sphericalAngle_mem_Icc _ _ _) (sphericalAngle_mem_Icc _ _ _)
      (cb.trans cc.symm)⟩
  · rintro ⟨hab, hbc⟩
    rw [hab, hbc] at sa sb sc
    exact ⟨Real.injOn_cos (side_mem_Icc _ _) (side_mem_Icc _ _) (sa.trans sb.symm),
      Real.injOn_cos (side_mem_Icc _ _) (side_mem_Icc _ _) (sb.trans sc.symm)⟩

private lemma norm_vec3_sq (a b c : ℝ) : ‖(!₂[a, b, c] : V3)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma inner_vec3 (a b c d e f : ℝ) :
    ⟪(!₂[a, b, c] : V3), !₂[d, e, f]⟫ = a * d + b * e + c * f := by
  simp [EuclideanSpace.inner_eq_ofLp_dotProduct]
  ring

/-- Given reals `p`, `q`, `r` with `r ^ 2 < 1` and `1 + 2pqr - p ^ 2 - q ^ 2 - r ^ 2 > 0`, there is
a spherical triangle with `⟪y, z⟫ = p`, `⟪z, x⟫ = q` and `⟪x, y⟫ = r`. -/
theorem exists_inner_eq_of_gram_pos (p q r : ℝ) (hc : r ^ 2 < 1)
    (hdet : 0 < 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) :
    ∃ T : SphericalTriangle, ⟪T.y, T.z⟫ = p ∧ ⟪T.z, T.x⟫ = q ∧ ⟪T.x, T.y⟫ = r := by
  let s := Real.sqrt (1 - r ^ 2)
  let d := Real.sqrt (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hc)
  have hd : 0 < d := Real.sqrt_pos.mpr hdet
  have hs₂ : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (sub_pos.mpr hc).le
  have hd₂ : d ^ 2 = 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2 :=
    Real.sq_sqrt hdet.le
  have hnormz : ‖(!₂[q, (p - q * r) / s, d / s] : V3)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [norm_vec3_sq]
    field_simp
    nlinarith [hs₂, hd₂]
  let T : SphericalTriangle :=
    { x := !₂[1, 0, 0]
      y := !₂[r, s, 0]
      z := !₂[q, (p - q * r) / s, d / s]
      norm_x := by
        apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
        norm_num [norm_vec3_sq]
      norm_y := by
        apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
        rw [norm_vec3_sq]
        nlinarith [hs₂]
      norm_z := hnormz
      positive := by
        simpa [EuclideanSpace.inner_eq_ofLp_dotProduct, EuclideanSpace.cross_apply, cross_apply,
          Matrix.vec3_dotProduct] using mul_pos hs (div_pos hd hs) }
  refine ⟨T, ?_, ?_, ?_⟩
  · change ⟪(!₂[r, s, 0] : V3), !₂[q, (p - q * r) / s, d / s]⟫ = p
    rw [inner_vec3]
    field_simp
    ring
  · change ⟪(!₂[q, (p - q * r) / s, d / s] : V3), !₂[1, 0, 0]⟫ = q
    simp [inner_vec3]
  · change ⟪(!₂[1, 0, 0] : V3), !₂[r, s, 0]⟫ = r
    simp [inner_vec3]

private lemma prescribed_angles_gram_positive (alpha beta gamma : ℝ)
    (hα : alpha ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hβ : beta ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hγ : gamma ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hsum : Real.pi < alpha + beta + gamma) :
    0 < 1 - Real.cos alpha ^ 2 - Real.cos beta ^ 2 - Real.cos gamma ^ 2 -
      2 * Real.cos alpha * Real.cos beta * Real.cos gamma := by
  have hb0 : beta ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hβ.1.le, by linarith [hβ.2, Real.pi_pos]⟩
  have hg0 : gamma ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hγ.1.le, by linarith [hγ.2, Real.pi_pos]⟩
  have ha0 : alpha ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩
  have hbg : Real.pi - (beta + gamma) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor <;> linarith [hβ.1, hβ.2, hγ.1, hγ.2]
  have hless : Real.cos alpha < Real.cos (Real.pi - (beta + gamma)) :=
    Real.strictAntiOn_cos hbg ha0 (by linarith)
  rw [Real.cos_pi_sub, Real.cos_add] at hless
  have cα : 0 ≤ Real.cos alpha := (nonobtuse_iff_cos_nonneg _ ha0).mp hα.2
  have cβ : 0 ≤ Real.cos beta := (nonobtuse_iff_cos_nonneg _ hb0).mp hβ.2
  have cγ : 0 ≤ Real.cos gamma := (nonobtuse_iff_cos_nonneg _ hg0).mp hγ.2
  have sβ : 0 < Real.sin beta := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])
  have sγ : 0 < Real.sin gamma :=
    Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2, Real.pi_pos])
  have hsq : (Real.cos alpha + Real.cos beta * Real.cos gamma) ^ 2 <
      (Real.sin beta * Real.sin gamma) ^ 2 := by
    apply (sq_lt_sq₀ (add_nonneg cα (mul_nonneg cβ cγ)) (mul_pos sβ sγ).le).mpr
    linarith
  have hb := Real.sin_sq_add_cos_sq beta
  have hg := Real.sin_sq_add_cos_sq gamma
  nlinarith [hsq, congrArg (fun t => t * Real.sin gamma ^ 2) hb,
    congrArg (fun t => t * Real.cos beta ^ 2) hg]

/-- **Triangles with prescribed angles.** For `α, β, γ ∈ (0, π / 2]` with `α + β + γ > π`, there
is a spherical triangle with angles `α`, `β`, `γ`. -/
theorem exists_of_angles (alpha beta gamma : ℝ)
    (hα : alpha ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hβ : beta ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hγ : gamma ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hsum : Real.pi < alpha + beta + gamma) :
    ∃ T : SphericalTriangle, T.alpha = alpha ∧ T.beta = beta ∧ T.gamma = gamma := by
  have hg : gamma ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨hγ.1.le, by linarith [hγ.2, Real.pi_pos]⟩
  have cγ : 0 ≤ Real.cos gamma := (nonobtuse_iff_cos_nonneg _ hg).mp hγ.2
  have cγ1 : Real.cos gamma < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ hg hγ.1
  have hcsq : (-Real.cos gamma) ^ 2 < 1 := by nlinarith
  have hd := prescribed_angles_gram_positive alpha beta gamma hα hβ hγ hsum
  have hd' : 0 < 1 + 2 * (-Real.cos alpha) * (-Real.cos beta) * (-Real.cos gamma) -
      (-Real.cos alpha) ^ 2 - (-Real.cos beta) ^ 2 - (-Real.cos gamma) ^ 2 := by
    nlinarith [hd]
  obtain ⟨Q, hqa, hqb, hqc⟩ := exists_inner_eq_of_gram_pos
    (-Real.cos alpha) (-Real.cos beta) (-Real.cos gamma) hcsq hd'
  have supplement_domain : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) →
      Real.pi - t ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2, Real.pi_pos]
  have qa : Q.a = Real.pi - alpha := by
    apply Real.injOn_cos (side_mem_Icc Q.y Q.z) (supplement_domain alpha hα)
    rw [← inner_eq_cos_angle_of_norm_eq_one Q.norm_y Q.norm_z, hqa, Real.cos_pi_sub]
  have qb : Q.b = Real.pi - beta := by
    apply Real.injOn_cos (side_mem_Icc Q.z Q.x) (supplement_domain beta hβ)
    rw [← inner_eq_cos_angle_of_norm_eq_one Q.norm_z Q.norm_x, hqb, Real.cos_pi_sub]
  have qc : Q.c = Real.pi - gamma := by
    apply Real.injOn_cos (side_mem_Icc Q.x Q.y) (supplement_domain gamma hγ)
    rw [← inner_eq_cos_angle_of_norm_eq_one Q.norm_x Q.norm_y, hqc, Real.cos_pi_sub]
  refine ⟨Q.polar, ?_, ?_, ?_⟩
  · rw [(polar_angles Q).1, qa]
    ring
  · rw [(polar_angles Q).2.1, qb]
    ring
  · rw [(polar_angles Q).2.2, qc]
    ring

/-- Two spherical triangles are *congruent* if a linear isometric equivalence of
`EuclideanSpace ℝ (Fin 3)` maps the vertices of the first to the corresponding vertices of the
second. -/
def Congruent (T U : SphericalTriangle) : Prop :=
  ∃ f : V3 ≃ₗᵢ[ℝ] V3, f T.x = U.x ∧ f T.y = U.y ∧ f T.z = U.z

private lemma isometry_tangent (f : V3 ≃ₗᵢ[ℝ] V3) (x y : V3) :
    f (sphereTangent x y) = sphereTangent (f x) (f y) := by
  simp [sphereTangent, f.inner_map_map]

/-- Congruent spherical triangles have the same angles. -/
theorem Congruent.angles_eq {T U : SphericalTriangle} (h : Congruent T U) :
    T.alpha = U.alpha ∧ T.beta = U.beta ∧ T.gamma = U.gamma := by
  obtain ⟨f, hx, hy, hz⟩ := h
  have angle_map (x y z : V3) : sphericalAngle (f x) (f y) (f z) = sphericalAngle x y z := by
    simp only [sphericalAngle, ← isometry_tangent]
    unfold angle
    rw [f.inner_map_map, f.norm_map, f.norm_map]
  exact ⟨by simpa only [SphericalTriangle.alpha, hx, hy, hz]
      using (angle_map T.x T.y T.z).symm,
    by simpa only [SphericalTriangle.beta, hx, hy, hz]
      using (angle_map T.y T.z T.x).symm,
    by simpa only [SphericalTriangle.gamma, hx, hy, hz]
      using (angle_map T.z T.x T.y).symm⟩

private lemma normal_triple_product (T : SphericalTriangle) :
    ⟪cross T.y T.z, cross (cross T.z T.x) (cross T.x T.y)⟫ =
      ⟪T.x, cross T.y T.z⟫ ^ 2 := by
  rw [EuclideanSpace.cross_cross_cross_eq_inner_smul, real_inner_smul_right,
    real_inner_comm (cross T.y T.z) T.x]
  ring

private lemma normals_linearIndependent (T : SphericalTriangle) :
    LinearIndependent ℝ ![cross T.y T.z, cross T.z T.x, cross T.x T.y] := by
  apply EuclideanSpace.linearIndependent_of_inner_cross_ne_zero
  rw [normal_triple_product]
  exact pow_ne_zero _ (ne_of_gt T.positive)

private def vertices (T : SphericalTriangle) : Fin 3 → V3 := ![T.x, T.y, T.z]

private def vertexBasis (T : SphericalTriangle) : Module.Basis (Fin 3) ℝ V3 :=
  basisOfLinearIndependentOfCardEqFinrank
    (EuclideanSpace.linearIndependent_of_inner_cross_ne_zero (ne_of_gt T.positive)) (by simp)

private lemma vertexBasis_apply (T : SphericalTriangle) (i : Fin 3) :
    T.vertexBasis i = T.vertices i := by
  simp [SphericalTriangle.vertexBasis, SphericalTriangle.vertices,
    coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma angles_determine_sides (T U : SphericalTriangle)
    (hα : T.alpha = U.alpha) (hβ : T.beta = U.beta) (hγ : T.gamma = U.gamma) :
    T.a = U.a ∧ T.b = U.b ∧ T.c = U.c := by
  have hc : Real.cos T.c = Real.cos U.c := by
    rw [cos_c_eq_div_of_angles T, cos_c_eq_div_of_angles U, hα, hβ, hγ]
  have ha : Real.cos T.a = Real.cos U.a := by
    have ht := cos_c_eq_div_of_angles T.cycle
    have hu := cos_c_eq_div_of_angles U.cycle
    change Real.cos T.a = (Real.cos T.beta * Real.cos T.gamma + Real.cos T.alpha) /
      (Real.sin T.beta * Real.sin T.gamma) at ht
    change Real.cos U.a = (Real.cos U.beta * Real.cos U.gamma + Real.cos U.alpha) /
      (Real.sin U.beta * Real.sin U.gamma) at hu
    rw [ht, hu, hα, hβ, hγ]
  have hb : Real.cos T.b = Real.cos U.b := by
    have ht := cos_c_eq_div_of_angles T.cycle.cycle
    have hu := cos_c_eq_div_of_angles U.cycle.cycle
    change Real.cos T.b = (Real.cos T.gamma * Real.cos T.alpha + Real.cos T.beta) /
      (Real.sin T.gamma * Real.sin T.alpha) at ht
    change Real.cos U.b = (Real.cos U.gamma * Real.cos U.alpha + Real.cos U.beta) /
      (Real.sin U.gamma * Real.sin U.alpha) at hu
    rw [ht, hu, hα, hβ, hγ]
  exact ⟨Real.injOn_cos (side_mem_Icc _ _) (side_mem_Icc _ _) ha,
    Real.injOn_cos (side_mem_Icc _ _) (side_mem_Icc _ _) hb,
    Real.injOn_cos (side_mem_Icc _ _) (side_mem_Icc _ _) hc⟩

private lemma sides_determine_gram (T U : SphericalTriangle)
    (ha : T.a = U.a) (hb : T.b = U.b) (hc : T.c = U.c) :
    ∀ i j, ⟪T.vertices i, T.vertices j⟫ = ⟪U.vertices i, U.vertices j⟫ := by
  have hxy : ⟪T.x, T.y⟫ = ⟪U.x, U.y⟫ := by
    rw [inner_eq_cos_angle_of_norm_eq_one T.norm_x T.norm_y,
      inner_eq_cos_angle_of_norm_eq_one U.norm_x U.norm_y]
    simpa only [SphericalTriangle.c] using congrArg Real.cos hc
  have hyz : ⟪T.y, T.z⟫ = ⟪U.y, U.z⟫ := by
    rw [inner_eq_cos_angle_of_norm_eq_one T.norm_y T.norm_z,
      inner_eq_cos_angle_of_norm_eq_one U.norm_y U.norm_z]
    simpa only [SphericalTriangle.a] using congrArg Real.cos ha
  have hzx : ⟪T.z, T.x⟫ = ⟪U.z, U.x⟫ := by
    rw [inner_eq_cos_angle_of_norm_eq_one T.norm_z T.norm_x,
      inner_eq_cos_angle_of_norm_eq_one U.norm_z U.norm_x]
    simpa only [SphericalTriangle.b] using congrArg Real.cos hb
  have hyx : ⟪T.y, T.x⟫ = ⟪U.y, U.x⟫ := by
    exact (real_inner_comm _ _).trans (hxy.trans (real_inner_comm _ _))
  have hxz : ⟪T.x, T.z⟫ = ⟪U.x, U.z⟫ := by
    exact (real_inner_comm _ _).trans (hzx.trans (real_inner_comm _ _))
  have hzy : ⟪T.z, T.y⟫ = ⟪U.z, U.y⟫ := by
    exact (real_inner_comm _ _).trans (hyz.trans (real_inner_comm _ _))
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [SphericalTriangle.vertices, T.norm_x, T.norm_y, T.norm_z,
      U.norm_x, U.norm_y, U.norm_z, hxy, hyz, hzx, hyx, hxz, hzy]

/-- Two spherical triangles are congruent if and only if they have the same angles `α`, `β`, `γ`. -/
theorem congruent_iff_angles_eq (T U : SphericalTriangle) :
    Congruent T U ↔ T.alpha = U.alpha ∧ T.beta = U.beta ∧ T.gamma = U.gamma := by
  constructor
  · exact Congruent.angles_eq
  · rintro ⟨hα, hβ, hγ⟩
    obtain ⟨ha, hb, hc⟩ := angles_determine_sides T U hα hβ hγ
    have hg := sides_determine_gram T U ha hb hc
    obtain ⟨f, hf⟩ :=
      Module.Basis.exists_linearIsometryEquiv_of_inner_eq T.vertexBasis U.vertexBasis
      (by intro i j; simpa only [vertexBasis_apply] using hg i j)
    refine ⟨f, ?_, ?_, ?_⟩
    · simpa [vertexBasis_apply, SphericalTriangle.vertices] using hf 0
    · simpa [vertexBasis_apply, SphericalTriangle.vertices] using hf 1
    · simpa [vertexBasis_apply, SphericalTriangle.vertices] using hf 2

end SphericalTriangle

end InnerProductGeometry
