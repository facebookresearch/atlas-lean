/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Inversion.Mobius

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Cross ratios and the similarity normal form of Möbius transformations

This file continues `MathlibExt/Geometry/Euclidean/Inversion/Mobius.lean`. For four points of
`OnePoint E` it defines the cross ratio
`MathlibExt.Geometry.Mobius.extendedEuclideanCrossRatio`, built from an extended distance: the
Euclidean distance between finite points, 1 between a finite point and `∞`, and 0 between `∞` and
itself (the 1 implements the convention that the factors at `∞` cancel). It proves that every
Möbius transformation preserves the cross ratio: the factors by which an inversion scales
distances at the two endpoints cancel in pairs.

It then identifies the Möbius transformations that fix the point at infinity. Such a map restricts
to a bijection of `E` that scales every distance by one positive factor, so by Mazur–Ulam applied
to the rescaled map it is an affine similarity. Conversely, translations, dilations, homotheties
`x ↦ a + r • x` and reflections in hyperplanes through the origin are Möbius, and in finite
dimension so is every linear isometry (a product of such reflections, by the Cartan–Dieudonné
theorem), hence every similarity `x ↦ a + r • φ x`. This gives transitivity: a Möbius
transformation carries any generalised sphere to any other, through the normal form that sends a
sphere through the inversion centre to a hyperplane.

## Main definitions

* `MathlibExt.Geometry.Mobius.extendedEuclideanDistance` and `extendedEuclideanCrossRatio`: the
  extended distance and the cross ratio of four points of `OnePoint E`.
* `MathlibExt.Geometry.Mobius.finiteRestriction`: the restriction to `E` of a bijection of
  `OnePoint E` fixing `∞`.

## Main results

* `MathlibExt.Geometry.Mobius.IsMobius.preserves_extendedCrossRatio`: Möbius transformations
  preserve cross ratios.
* `MathlibExt.Geometry.Mobius.IsMobius.finiteRestriction_similarity` and
  `IsMobius.finiteRestriction_affine_similarity`: a Möbius transformation fixing `∞` restricts to
  an affine similarity of `E`.
* `MathlibExt.Geometry.Mobius.isMobius_affineSimilarity`: in finite dimension, every similarity
  of `E` extends to a Möbius transformation.
* `MathlibExt.Geometry.Mobius.exists_isMobius_image_eq_coefficientSphere` and
  `IsGeneralizedSphere.exists_isMobius_image_eq`: every generalised sphere can be carried to a
  fixed hyperplane, and Möbius transformations act transitively on generalised spheres.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, GTM 149, §4.1–4.3.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace OnePoint RealInnerProductSpace Topology

namespace MathlibExt.Geometry.Mobius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit vector of `E`, used as the normal of a hyperplane. -/
abbrev UnitNormal (E : Type*) [NormedAddCommGroup E] := {normal : E // ‖normal‖ = 1}

private lemma unit_inner_self {a : E} (ha : ‖a‖ = 1) : ⟪a, a⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, ha, one_pow]

private lemma planeReflection_linearPart {a : E} (ha : ‖a‖ = 1) (x : E) :
    ((ℝ ∙ a)ᗮ.reflection : E → E) x = planeReflection a 0 x := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [ha, planeReflection]
  module

private lemma inversion_ne_center {a x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ a) :
    EuclideanGeometry.inversion a r x ≠ a :=
  fun h => hx ((EuclideanGeometry.inversion_eq_center hr.ne').mp h)

private theorem normalized_normal_unit (normal : E) (hnormal : normal ≠ 0) :
    ‖(1 / ‖normal‖) • normal‖ = 1 := by
  have hn : ‖normal‖ ≠ 0 := norm_ne_zero_iff.mpr hnormal
  simp [norm_smul, hn]

/-- A nonzero vector rescaled to a unit normal. -/
noncomputable def normalizeNormal (normal : E) (nonzero : normal ≠ 0) : UnitNormal E :=
  ⟨(1 / ‖normal‖) • normal, by
    have positive := norm_pos_iff.mpr nonzero
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr positive)]
    field_simp⟩

/-- Rescaling a normal does not change the line it spans. -/
theorem normalizeNormal_span (normal : E) (nonzero : normal ≠ 0) :
    ℝ ∙ (normalizeNormal normal nonzero).1 = ℝ ∙ normal := by
  apply Submodule.span_singleton_smul_eq
  exact isUnit_iff_ne_zero.mpr (one_div_ne_zero (norm_ne_zero_iff.mpr nonzero))

/-- Reflection in the hyperplane through the origin with unit normal `normal`, as a linear
isometry. -/
noncomputable def unitNormalReflection (normal : UnitNormal E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ normal.1)ᗮ.reflection

/-- The value of the linear reflection in a unit normal. -/
theorem unitNormalReflection_apply (normal : UnitNormal E) (point : E) :
    unitNormalReflection normal point = planeReflection normal.1 0 point :=
  planeReflection_linearPart normal.2 point

/-- The extended distance between two points of `OnePoint E`: the Euclidean distance between
finite points, 1 between a finite point and `∞`, and 0 between `∞` and itself. It is used only
inside cross ratios, where the value 1 implements the convention that the factors at `∞`
cancel. -/
noncomputable def extendedEuclideanDistance (x y : OnePoint E) : ℝ :=
  x.elim (y.elim 0 (fun _ => 1)) (fun a => y.elim 1 (fun b => dist a b))

omit [InnerProductSpace ℝ E] in
@[simp]
theorem extendedEuclideanDistance_coe_coe (x y : E) :
    extendedEuclideanDistance (x : OnePoint E) y = dist x y := rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem extendedEuclideanDistance_infty_coe (x : E) :
    extendedEuclideanDistance ∞ (x : OnePoint E) = 1 := rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem extendedEuclideanDistance_coe_infty (x : E) :
    extendedEuclideanDistance (x : OnePoint E) ∞ = 1 := rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem extendedEuclideanDistance_infty_infty :
    extendedEuclideanDistance (∞ : OnePoint E) ∞ = 0 := rfl

omit [InnerProductSpace ℝ E] in
/-- The extended distance from a point to itself is zero. -/
@[simp]
theorem extendedEuclideanDistance_self (x : OnePoint E) : extendedEuclideanDistance x x = 0 := by
  induction x using OnePoint.rec <;> simp

/-- The cross ratio `d(u, x) d(v, y) / (d(u, v) d(x, y))` of four points of `OnePoint E`, for the
extended distance `d` of `extendedEuclideanDistance`, so that a factor `d(·, ∞)` counts as 1.
When `u = v` or `x = y` the denominator vanishes and the value is 0, by Lean's convention for
division by zero; Ratcliffe defines the cross ratio only for `u ≠ v` and `x ≠ y`. -/
noncomputable def extendedEuclideanCrossRatio (u v x y : OnePoint E) : ℝ :=
  extendedEuclideanDistance u x * extendedEuclideanDistance v y /
    (extendedEuclideanDistance u v * extendedEuclideanDistance x y)

omit [InnerProductSpace ℝ E] in
/-- The cross ratio vanishes when its first two points coincide. -/
theorem extendedEuclideanCrossRatio_self_left (u x y : OnePoint E) :
    extendedEuclideanCrossRatio u u x y = 0 := by
  simp [extendedEuclideanCrossRatio]

omit [InnerProductSpace ℝ E] in
/-- The cross ratio vanishes when its last two points coincide. -/
theorem extendedEuclideanCrossRatio_self_right (u v x : OnePoint E) :
    extendedEuclideanCrossRatio u v x x = 0 := by
  simp [extendedEuclideanCrossRatio]

/-- `r / dist x a`, the square root of the local scaling factor `r² / dist x a ²` of inversion in
the sphere of centre `a` and radius `r` at a point `x`, taken to be `r` at `∞` and `1 / r` at the
centre. -/
noncomputable def inversionPointScale (a : E) (r : ℝ) (z : OnePoint E) : ℝ := by
  classical
  exact z.elim r (fun x => if x = a then 1 / r else r / dist x a)

omit [InnerProductSpace ℝ E] in
/-- For `r > 0` the point scale is positive at every point, including `∞` and the centre. -/
theorem inversionPointScale_pos (a : E) (r : ℝ) (hr : 0 < r) (z : OnePoint E) :
    0 < inversionPointScale a r z := by
  classical
  induction z using OnePoint.rec with
  | infty => exact hr
  | coe x =>
    by_cases hx : x = a
    · simpa [inversionPointScale, hx] using one_div_pos.mpr hr
    · simpa [inversionPointScale, hx] using div_pos hr (dist_pos.mpr hx)

/-- Inversion in a sphere multiplies the extended distance of two points by the product of the two
point scales. -/
theorem extendedInversion_distance_scale (a : E) (r : ℝ) (hr : 0 < r)
    (x y : OnePoint E) :
    extendedEuclideanDistance (extendedInversion a r x) (extendedInversion a r y) =
      inversionPointScale a r x * inversionPointScale a r y * extendedEuclideanDistance x y := by
  classical
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => simp [extendedInversion, extendedEuclideanDistance, inversionPointScale]
    | coe y =>
      by_cases hy : y = a
      · subst y
        simp [extendedInversion, extendedEuclideanDistance, inversionPointScale, hr.ne']
      · simp only [extendedInversion, OnePoint.elim_infty, OnePoint.elim_some,
          ite_eq_right hy, extendedEuclideanDistance, inversionPointScale]
        rw [EuclideanGeometry.dist_center_inversion, dist_comm a y]
        ring
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      by_cases hx : x = a
      · subst x
        simp [extendedInversion, extendedEuclideanDistance, inversionPointScale, hr.ne']
      · simp only [extendedInversion, OnePoint.elim_infty, OnePoint.elim_some,
          ite_eq_right hx, extendedEuclideanDistance, inversionPointScale]
        rw [EuclideanGeometry.dist_inversion_center]
        ring
    | coe y =>
      by_cases hx : x = a <;> by_cases hy : y = a
      · subst x
        subst y
        simp [extendedInversion, extendedEuclideanDistance, inversionPointScale]
      · subst x
        simp only [extendedInversion, OnePoint.elim_some, ite_eq_left,
          ite_eq_right hy, OnePoint.elim_infty, extendedEuclideanDistance, inversionPointScale]
        rw [dist_comm a y]
        field_simp [hr.ne', dist_ne_zero.mpr hy]
      · subst y
        simp only [extendedInversion, OnePoint.elim_some, ite_eq_left,
          ite_eq_right hx, OnePoint.elim_infty, extendedEuclideanDistance, inversionPointScale]
        field_simp [hr.ne', dist_ne_zero.mpr hx]
      · simp only [extendedInversion, OnePoint.elim_some, ite_eq_right hx,
          ite_eq_right hy, extendedEuclideanDistance, inversionPointScale]
        rw [EuclideanGeometry.dist_inversion_inversion hx hy r]
        ring

/-- Inversion in a sphere preserves cross ratios, the scaling factors cancelling in pairs. -/
theorem extendedInversion_preserves_crossRatio (a : E) (r : ℝ) (hr : 0 < r)
    (u v x y : OnePoint E) :
    extendedEuclideanCrossRatio (extendedInversion a r u) (extendedInversion a r v)
      (extendedInversion a r x) (extendedInversion a r y) =
        extendedEuclideanCrossRatio u v x y := by
  have hu := (inversionPointScale_pos a r hr u).ne'
  have hv := (inversionPointScale_pos a r hr v).ne'
  have hx := (inversionPointScale_pos a r hr x).ne'
  have hy := (inversionPointScale_pos a r hr y).ne'
  simp only [extendedEuclideanCrossRatio, extendedInversion_distance_scale a r hr]
  field_simp

/-- A hyperplane reflection preserves distances. -/
theorem extendedPlaneReflection_distance {a : E} (ha : ‖a‖ = 1) (t : ℝ)
    (x y : OnePoint E) :
    extendedEuclideanDistance (extendedPlaneReflection a t x) (extendedPlaneReflection a t y) =
      extendedEuclideanDistance x y := by
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec <;> rfl
  | coe x =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y => exact (planeReflection_isometry ha t).dist_eq x y

/-- **Möbius transformations preserve cross ratios**, for every quadruple of points, including
those with coincident points where the cross ratio is 0. -/
theorem IsMobius.preserves_extendedCrossRatio {f : OnePoint E → OnePoint E}
    (hf : IsMobius f) (u v x y : OnePoint E) :
    extendedEuclideanCrossRatio (f u) (f v) (f x) (f y) =
      extendedEuclideanCrossRatio u v x y := by
  induction hf generalizing u v x y with
  | identity => rfl
  | plane a t ha => simp only [extendedEuclideanCrossRatio, extendedPlaneReflection_distance ha t]
  | sphere a r hr => exact extendedInversion_preserves_crossRatio a r hr u v x y
  | comp hf hg ihf ihg =>
    simp only [Function.comp_apply]
    rw [ihf, ihg]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A bijection of `OnePoint E` fixing `∞` sends finite points to finite points. -/
theorem finite_image_exists {f : OnePoint E → OnePoint E} (hf : Function.Bijective f)
    (hinfty : f ∞ = ∞) (x : E) : ∃ y : E, f ↑x = ↑y := by
  have hne : f ↑x ≠ ∞ := by
    intro h
    have := hf.injective (h.trans hinfty.symm)
    exact OnePoint.coe_ne_infty x this
  cases h : f ↑x using OnePoint.rec with
  | infty => exact False.elim (hne h)
  | coe y => exact ⟨y, rfl⟩

/-- The restriction to `E` of a bijection of `OnePoint E` fixing `∞`. -/
noncomputable def finiteRestriction {f : OnePoint E → OnePoint E} (hf : Function.Bijective f)
    (hinfty : f ∞ = ∞) (x : E) : E := (finite_image_exists hf hinfty x).choose

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The restriction agrees with the original map on finite points. -/
theorem finiteRestriction_apply {f : OnePoint E → OnePoint E} (hf : Function.Bijective f)
    (hinfty : f ∞ = ∞) (x : E) : f ↑x = ↑(finiteRestriction hf hinfty x) :=
  (finite_image_exists hf hinfty x).choose_spec

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The restriction of a bijection fixing `∞` is a bijection of `E`. -/
theorem finiteRestriction_bijective {f : OnePoint E → OnePoint E}
    (hf : Function.Bijective f) (hinfty : f ∞ = ∞) :
    Function.Bijective (finiteRestriction hf hinfty) := by
  constructor
  · intro x y hxy
    have h := hf.injective ((finiteRestriction_apply hf hinfty x).trans
      ((congrArg OnePoint.some hxy).trans (finiteRestriction_apply hf hinfty y).symm))
    exact OnePoint.coe_injective h
  · intro y
    obtain ⟨z, hz⟩ := hf.surjective ↑y
    cases z using OnePoint.rec with
    | infty =>
      rw [hinfty] at hz
      exact False.elim (OnePoint.infty_ne_coe y hz)
    | coe x =>
      refine ⟨x, ?_⟩
      apply OnePoint.coe_injective
      exact (finiteRestriction_apply hf hinfty x).symm.trans hz

/-- **A Möbius transformation fixing `∞` is a similarity.** Its restriction to `E` scales all
distances by one positive factor. -/
theorem IsMobius.finiteRestriction_similarity {f : OnePoint E → OnePoint E}
    (hf : IsMobius f) (hinfty : f ∞ = ∞) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ x y : E,
      dist (finiteRestriction hf.bijective hinfty x) (finiteRestriction hf.bijective hinfty y) =
        scale * dist x y := by
  classical
  let g := finiteRestriction hf.bijective hinfty
  have hfinite (x : E) : f ↑x = ↑(g x) := finiteRestriction_apply hf.bijective hinfty x
  have hg := finiteRestriction_bijective hf.bijective hinfty
  by_cases hsub : Subsingleton E
  · have := hsub
    refine ⟨1, by norm_num, ?_⟩
    intro x y
    have hxy := Subsingleton.elim x y
    subst y
    simp
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨reference, hreference⟩ := exists_ne (0 : E)
    have hdist : 0 < dist (0 : E) reference := dist_pos.mpr hreference.symm
    have hdistg : 0 < dist (g 0) (g reference) := by
      apply dist_pos.mpr
      exact fun h => hreference (hg.injective h.symm)
    let scale := dist (g 0) (g reference) / dist (0 : E) reference
    have hscale : 0 < scale := div_pos hdistg hdist
    have hradius (x : E) : dist (g 0) (g x) = scale * dist (0 : E) x := by
      have h := hf.preserves_extendedCrossRatio (↑(0 : E)) ↑reference ↑x ∞
      rw [hfinite 0, hfinite reference, hfinite x, hinfty] at h
      simp only [extendedEuclideanCrossRatio, extendedEuclideanDistance,
        OnePoint.elim_some, OnePoint.elim_infty, mul_one] at h
      change dist (g 0) (g x) / dist (g 0) (g reference) =
        dist (0 : E) x / dist (0 : E) reference at h
      rw [div_eq_div_iff hdistg.ne' hdist.ne'] at h
      dsimp [scale]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hdist.ne').mpr
      nlinarith [h]
    refine ⟨scale, hscale, ?_⟩
    intro x y
    by_cases hy : y = 0
    · subst y
      simpa only [dist_comm] using hradius x
    · have h := hf.preserves_extendedCrossRatio ∞ ↑x (↑(0 : E)) ↑y
      rw [hinfty, hfinite x, hfinite 0, hfinite y] at h
      simp only [extendedEuclideanCrossRatio, extendedEuclideanDistance,
        OnePoint.elim_some, OnePoint.elim_infty, one_mul] at h
      have hdy : dist (0 : E) y ≠ 0 := dist_ne_zero.mpr (Ne.symm hy)
      have hdgy : dist (g 0) (g y) ≠ 0 := by
        apply dist_ne_zero.mpr
        exact fun h => hy (hg.injective h.symm)
      rw [div_eq_div_iff hdgy hdy, hradius y] at h
      apply (mul_right_cancel₀ hdy)
      nlinarith [h]

/-- A surjective similarity of `E` is affine, by Mazur–Ulam applied to its rescaling. -/
theorem metricSimilarity_affine (g : E → E) (hg : Function.Surjective g)
    (scale : ℝ) (hscale : 0 < scale)
    (hdist : ∀ x y, dist (g x) (g y) = scale * dist x y) :
    ∃ orthogonal : E ≃ₗᵢ[ℝ] E, ∀ x, g x = g 0 + scale • orthogonal x := by
  let normalized : E → E := fun x => (1 / scale) • g x
  have hnormalized : Function.Bijective normalized := by
    constructor
    · intro x y hxy
      have hg : g x = g y := by
        have h := congrArg (fun z : E => scale • z) hxy
        simpa [normalized, smul_smul, hscale.ne'] using h
      have h := hdist x y
      rw [hg, dist_self] at h
      exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hscale.ne')
    · intro y
      obtain ⟨x, hx⟩ := hg (scale • y)
      refine ⟨x, ?_⟩
      simp [normalized, hx, smul_smul, hscale.ne']
  have hisometry : Isometry normalized := by
    apply Isometry.of_dist_eq
    intro x y
    change dist ((1 / scale) • g x) ((1 / scale) • g y) = dist x y
    rw [dist_smul₀, hdist]
    simp [Real.norm_eq_abs, abs_of_pos hscale, hscale.ne']
  let normalizedEquiv : E ≃ᵢ E := {
    toEquiv := Equiv.ofBijective normalized hnormalized
    isometry_toFun := hisometry }
  refine ⟨normalizedEquiv.toRealLinearIsometryEquiv, ?_⟩
  intro x
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  change g x = g 0 + scale • ((1 / scale) • g x - (1 / scale) • g 0)
  simp only [smul_sub, smul_smul, mul_one_div_cancel hscale.ne', one_smul]
  abel

/-- The restriction of a Möbius transformation fixing `∞` is an affine similarity. -/
theorem IsMobius.finiteRestriction_affine_similarity {f : OnePoint E → OnePoint E}
    (hf : IsMobius f) (hinfty : f ∞ = ∞) :
    ∃ scale : ℝ, 0 < scale ∧ ∃ orthogonal : E ≃ₗᵢ[ℝ] E, ∀ x : E,
      finiteRestriction hf.bijective hinfty x = finiteRestriction hf.bijective hinfty 0 +
        scale • orthogonal x := by
  obtain ⟨scale, hscale, hdist⟩ := hf.finiteRestriction_similarity hinfty
  obtain ⟨orthogonal, horthogonal⟩ := metricSimilarity_affine
    (finiteRestriction hf.bijective hinfty)
    (finiteRestriction_bijective hf.bijective hinfty).surjective scale hscale hdist
  exact ⟨scale, hscale, orthogonal, horthogonal⟩

/-- Translations are Möbius transformations. -/
theorem isMobius_translation (b : E) : IsMobius (OnePoint.map (fun x : E => b + x)) := by
  classical
  by_cases hb : b = 0
  · subst b
    simp only [zero_add]
    change IsMobius (OnePoint.map (id : E → E))
    rw [OnePoint.map_id]
    exact IsMobius.identity
  · let normal := (1 / ‖b‖) • b
    have hn : ‖normal‖ = 1 := normalized_normal_unit b hb
    have hnorm : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    have heq : OnePoint.map (fun x : E => b + x) =
        extendedPlaneReflection normal (‖b‖ / 2) ∘ extendedPlaneReflection normal 0 := by
      funext z
      induction z using OnePoint.rec with
      | infty => rfl
      | coe x =>
        change (↑(b + x) : OnePoint E) =
          ↑(planeReflection normal (‖b‖ / 2) (planeReflection normal 0 x))
        congr 1
        simp only [planeReflection, inner_add_right, inner_smul_right, unit_inner_self hn]
        have hcancel : ‖b‖ • normal = b := by
          simp [normal, smul_smul, hnorm]
        have hform : x + ‖b‖ • normal = b + x := by rw [hcancel]; abel
        rw [← hform]
        module
    rw [heq]
    exact .comp (.plane normal (‖b‖ / 2) hn) (.plane normal 0 hn)

/-- Dilations by a positive factor are Möbius transformations. -/
theorem isMobius_dilation (scale : ℝ) (hscale : 0 < scale) :
    IsMobius (OnePoint.map (fun x : E => scale • x)) := by
  classical
  have heq : OnePoint.map (fun x : E => scale • x) =
      extendedInversion (0 : E) (Real.sqrt scale) ∘ extendedInversion 0 1 := by
    funext z
    induction z using OnePoint.rec with
    | infty => simp [extendedInversion]
    | coe x =>
      by_cases hx : x = 0
      · subst x
        simp [extendedInversion]
      · have hinv : EuclideanGeometry.inversion (0 : E) 1 x ≠ 0 :=
          inversion_ne_center (by norm_num) hx
        simp only [Function.comp_apply, OnePoint.map_some, extendedInversion,
          OnePoint.elim_some, ite_eq_right hx, ite_eq_right hinv]
        rw [dilation_as_two_inversions scale hscale x hx]
  rw [heq]
  exact .comp (.sphere 0 (Real.sqrt scale) (Real.sqrt_pos.mpr hscale))
    (.sphere 0 1 (by norm_num))

/-- Homotheties `x ↦ a + r • x` with `r > 0` are Möbius transformations. -/
theorem isMobius_addSMulHomeomorph (a : E) (r : ℝ) (hr : 0 < r) :
    IsMobius (addSMulHomeomorph a r hr).onePointCongr := by
  have heq : ((addSMulHomeomorph a r hr).onePointCongr : OnePoint E → OnePoint E) =
      OnePoint.map (fun x : E => a + x) ∘ OnePoint.map (fun x : E => r • x) := by
    funext z
    induction z using OnePoint.rec <;> rfl
  rw [heq]
  exact .comp (isMobius_translation a) (isMobius_dilation r hr)

/-- Reflection in a hyperplane through the origin is a Möbius transformation. -/
theorem isMobius_normalReflection (normal : E) (hnormal : normal ≠ 0) :
    IsMobius (OnePoint.map ((ℝ ∙ normal)ᗮ.reflection : E → E)) := by
  let unit := normalizeNormal normal hnormal
  have heq : OnePoint.map ((ℝ ∙ normal)ᗮ.reflection : E → E) =
      extendedPlaneReflection unit.1 0 := by
    funext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      change (↑((ℝ ∙ normal)ᗮ.reflection x) : OnePoint E) = ↑(planeReflection unit.1 0 x)
      have h := unitNormalReflection_apply (normalizeNormal normal hnormal) x
      unfold unitNormalReflection at h
      exact congrArg OnePoint.some (by simpa only [normalizeNormal_span] using h)
  rw [heq]
  exact .plane unit.1 0 unit.2

/-- In finite dimension, every linear isometry of `E` is a Möbius transformation: by the
Cartan–Dieudonné theorem it is a product of reflections in hyperplanes through the origin
(GTM 149, §4.1). -/
theorem isMobius_linearIsometryEquiv [FiniteDimensional ℝ E] (orthogonal : E ≃ₗᵢ[ℝ] E) :
    IsMobius (OnePoint.map orthogonal) := by
  obtain ⟨normals, -, rfl⟩ := orthogonal.reflections_generate_dim
  induction normals with
  | nil =>
    simp only [List.map_nil, List.prod_nil, LinearIsometryEquiv.coe_one, OnePoint.map_id]
    exact .identity
  | cons normal rest ih =>
    rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, OnePoint.map_comp]
    refine .comp ?_ ih
    by_cases hnormal : normal = 0
    · subst normal
      have hid : (((ℝ ∙ (0 : E))ᗮ.reflection : E ≃ₗᵢ[ℝ] E) : E → E) = id := by
        funext x
        exact (Submodule.reflection_eq_self_iff x).mpr (by simp)
      rw [hid, OnePoint.map_id]
      exact .identity
    · exact isMobius_normalReflection normal hnormal

/-- In finite dimension, every similarity `x ↦ a + r • φ x` of `E`, with `r > 0` and `φ` a linear
isometry, is a Möbius transformation. -/
theorem isMobius_affineSimilarity [FiniteDimensional ℝ E] (a : E) (r : ℝ) (hr : 0 < r)
    (orthogonal : E ≃ₗᵢ[ℝ] E) :
    IsMobius (OnePoint.map fun x : E => a + r • orthogonal x) := by
  have heq : (fun x : E => a + r • orthogonal x) =
      (fun x : E => a + x) ∘ (fun x : E => r • x) ∘ orthogonal := rfl
  rw [heq, OnePoint.map_comp, OnePoint.map_comp]
  exact .comp (isMobius_translation a) (.comp (isMobius_dilation r hr)
    (isMobius_linearIsometryEquiv orthogonal))

/-- The image of a coefficient sphere under a linear isometry. -/
theorem orthogonal_coefficientSphere_image (orthogonal : E ≃ₗᵢ[ℝ] E)
    (leading : ℝ) (normal : E) (constant : ℝ) :
    OnePoint.map orthogonal '' coefficientSphere leading normal constant =
      coefficientSphere leading (orthogonal normal) constant := by
  have hmem (z : OnePoint E) :
      OnePoint.map orthogonal z ∈ coefficientSphere leading (orthogonal normal) constant ↔
        z ∈ coefficientSphere leading normal constant := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      change sphereEquation leading (orthogonal normal) constant (orthogonal x) ↔
        sphereEquation leading normal constant x
      simp [sphereEquation]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    refine ⟨OnePoint.map orthogonal.symm y, ?_, ?_⟩
    · apply (hmem _).mp
      have heq : OnePoint.map orthogonal (OnePoint.map orthogonal.symm y) = y := by
        induction y using OnePoint.rec <;> simp
      simpa only [heq] using hy
    · induction y using OnePoint.rec <;> simp

/-- The homothety `x ↦ a + r • x` carries the unit sphere to the sphere of centre `a` and
radius `r`. -/
theorem addSMulHomeomorph_unitSphere_image (a : E) (r : ℝ) (hr : 0 < r) :
    (addSMulHomeomorph a r hr).onePointCongr '' (OnePoint.some '' Metric.sphere (0 : E) 1) =
      OnePoint.some '' Metric.sphere a r := by
  have hunit : OnePoint.some '' Metric.sphere (0 : E) 1 = coefficientSphere 1 (0 : E) (-1) := by
    simpa using (coefficientSphere_euclideanSphere (0 : E) 1 (by norm_num)).symm
  rw [hunit, addSMulHomeomorph_coefficientSphere_image]
  simpa [sub_eq_add_neg] using coefficientSphere_euclideanSphere a r hr

/-- The height formula for inversion in the sphere of radius `√2` about a unit vector. -/
theorem unitSphereInversion_height {pole x : E} (hpole : ‖pole‖ = 1) (hx : x ≠ pole) :
    ⟪pole, EuclideanGeometry.inversion pole (Real.sqrt 2) x⟫_ℝ =
      (‖x‖ ^ 2 - 1) / ‖x - pole‖ ^ 2 := by
  have hden : ‖x - pole‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hq := norm_sub_sq_real x pole
  rw [hpole] at hq
  rw [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, dist_eq_norm]
  simp only [inner_add_right, inner_smul_right, inner_sub_right, unit_inner_self hpole,
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [real_inner_comm x pole]
  field_simp [hden]
  nlinarith [hq]

/-- Inversion in the sphere of radius `√2` about a point of the unit sphere carries the unit sphere
onto the hyperplane through the origin orthogonal to that point, with `∞` adjoined: the coefficient
sphere `coefficientSphere 0 pole 0 = {x | ⟪pole, x⟫ = 0} ∪ {∞}`. -/
theorem unitSphereInversion_unitSphere_image (pole : E) (hpole : ‖pole‖ = 1) :
    extendedInversion pole (Real.sqrt 2) '' (OnePoint.some '' Metric.sphere (0 : E) 1) =
      coefficientSphere 0 pole 0 := by
  classical
  have hmem (z : OnePoint E) :
      extendedInversion pole (Real.sqrt 2) z ∈ coefficientSphere 0 pole 0 ↔
        z ∈ OnePoint.some '' Metric.sphere (0 : E) 1 := by
    induction z using OnePoint.rec with
    | infty => simp [extendedInversion, coefficientSphere, sphereEquation, hpole]
    | coe x =>
      by_cases hx : x = pole
      · subst x
        simp [extendedInversion, coefficientSphere, hpole]
      · simp only [extendedInversion, OnePoint.elim_some, ite_eq_right hx,
          coefficientSphere, Set.mem_ofPred_eq, OnePoint.elim_some,
          OnePoint.coe_injective.mem_set_image, Metric.mem_sphere, dist_eq_norm, sub_zero]
        have hheight := unitSphereInversion_height hpole hx
        have hden : ‖x - pole‖ ^ 2 ≠ 0 := pow_ne_zero 2
          (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
        unfold sphereEquation
        simp only [zero_mul, zero_sub, add_zero]
        rw [hheight]
        constructor
        · intro h
          have hn : ‖x‖ ^ 2 - 1 = 0 := by
            have hdiv : (‖x‖ ^ 2 - 1) / ‖x - pole‖ ^ 2 = 0 := by linarith
            exact (div_eq_zero_iff.mp hdiv).resolve_right hden
          nlinarith [norm_nonneg x]
        · intro h
          rw [h]
          norm_num
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    have hinv : Function.Involutive (extendedInversion pole (Real.sqrt 2)) :=
      extendedInversion_involutive pole (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    refine ⟨extendedInversion pole (Real.sqrt 2) y, ?_, hinv y⟩
    apply (hmem _).mp
    simpa only [hinv y] using hy

/-- The inverse of a homothety is a Möbius transformation. -/
theorem isMobius_addSMulHomeomorph_symm (a : E) (r : ℝ) (hr : 0 < r) :
    IsMobius (addSMulHomeomorph a r hr).onePointCongr.symm := by
  rw [addSMulHomeomorph_onePointCongr_symm]
  exact isMobius_addSMulHomeomorph ((-1 / r) • a) (1 / r) (one_div_pos.mpr hr)

/-- The hyperplane branch of `IsGeneralizedSphere`, read as a coefficient sphere. -/
private theorem insert_infty_hyperplane_eq (a : E) (t : ℝ) :
    insert ∞ (OnePoint.some '' hyperplane a t) = coefficientSphere 0 a (2 * t) := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp [coefficientSphere]
  | coe x =>
    rw [coefficientSphere_hyperplane]
    simp [OnePoint.coe_injective.mem_set_image]

/-- **Every generalised sphere can be moved to a fixed hyperplane** by a Möbius transformation:
the hyperplane through the origin orthogonal to a unit vector `pole`, with `∞` adjoined
(`coefficientSphere 0 pole 0`). -/
theorem exists_isMobius_image_eq_coefficientSphere (pole : E) (hpole : ‖pole‖ = 1)
    {points : Set (OnePoint E)} (hpoints : IsGeneralizedSphere points) :
    ∃ f : OnePoint E → OnePoint E, IsMobius f ∧ f '' points = coefficientSphere 0 pole 0 := by
  rcases hpoints with ⟨a, r, hr, rfl⟩ | ⟨a, t, ha, rfl⟩
  · let similarity := (addSMulHomeomorph a r hr).onePointCongr
    have hforward : similarity '' (OnePoint.some '' Metric.sphere (0 : E) 1) =
        OnePoint.some '' Metric.sphere a r := addSMulHomeomorph_unitSphere_image a r hr
    have hback : similarity.symm '' (OnePoint.some '' Metric.sphere a r) =
        OnePoint.some '' Metric.sphere (0 : E) 1 := by
      rw [← hforward, ← Set.image_comp]
      have hinverse : (similarity.symm : OnePoint E → OnePoint E) ∘ similarity = id :=
        funext similarity.symm_apply_apply
      rw [hinverse, Set.image_id]
    refine ⟨extendedInversion pole (Real.sqrt 2) ∘ similarity.symm,
      .comp (.sphere pole (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)))
        (isMobius_addSMulHomeomorph_symm a r hr), ?_⟩
    rw [Set.image_comp, hback, unitSphereInversion_unitSphere_image pole hpole]
  · rw [insert_infty_hyperplane_eq]
    let translation := (addSMulHomeomorph ((-t) • a) 1 (by norm_num)).onePointCongr
    have htranslate : translation '' coefficientSphere 0 a (2 * t) =
        coefficientSphere 0 a 0 := by
      rw [addSMulHomeomorph_coefficientSphere_image]
      have hc : (0 : ℝ) * ‖(-t) • a‖ ^ 2 +
          2 * 1 * ⟪a, (-t) • a⟫_ℝ + 2 * t * 1 ^ 2 = 0 := by
        simp only [zero_mul, inner_smul_right, unit_inner_self ha]
        ring
      simp only [zero_smul, one_smul, zero_add, hc]
    by_cases heq : a = pole
    · subst a
      exact ⟨translation, isMobius_addSMulHomeomorph ((-t) • pole) 1 (by norm_num), htranslate⟩
    · let orthogonal := (ℝ ∙ (a - pole))ᗮ.reflection
      have hnormal : orthogonal a = pole :=
        Submodule.reflection_sub (ha.trans hpole.symm)
      refine ⟨OnePoint.map orthogonal ∘ translation,
        .comp (isMobius_normalReflection (a - pole) (sub_ne_zero.mpr heq))
          (isMobius_addSMulHomeomorph ((-t) • a) 1 (by norm_num)), ?_⟩
      rw [Set.image_comp, htranslate, orthogonal_coefficientSphere_image, hnormal]

/-- **Möbius transformations act transitively on generalised spheres.** -/
theorem IsGeneralizedSphere.exists_isMobius_image_eq
    {source target : Set (OnePoint E)} (hsource : IsGeneralizedSphere source)
    (htarget : IsGeneralizedSphere target) :
    ∃ f : OnePoint E → OnePoint E, IsMobius f ∧ f '' source = target := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the zero space there are no unit vectors and every sphere is empty.
    have hempty {points : Set (OnePoint E)} (h : IsGeneralizedSphere points) : points = ∅ := by
      rcases h with ⟨a, r, hr, rfl⟩ | ⟨a, t, ha, rfl⟩
      · refine Set.eq_empty_of_forall_notMem ?_
        rintro _ ⟨x, hx, -⟩
        rw [Metric.mem_sphere, Subsingleton.elim x a, dist_self] at hx
        exact hr.ne hx
      · rw [Subsingleton.elim a 0, norm_zero] at ha
        exact absurd ha zero_ne_one
    exact ⟨id, .identity, by rw [hempty hsource, hempty htarget, Set.image_empty]⟩
  obtain ⟨reference, hreference⟩ := exists_ne (0 : E)
  let pole := (1 / ‖reference‖) • reference
  have hpole : ‖pole‖ = 1 := normalized_normal_unit reference hreference
  obtain ⟨first, hfirst, hfirstimage⟩ :=
    exists_isMobius_image_eq_coefficientSphere pole hpole hsource
  obtain ⟨last, hlast, hlastimage⟩ :=
    exists_isMobius_image_eq_coefficientSphere pole hpole htarget
  obtain ⟨inverse, hinverse, hleft, hright⟩ := hlast.exists_inverse
  have hback : inverse '' coefficientSphere 0 pole 0 = target := by
    rw [← hlastimage, ← Set.image_comp]
    have heq : inverse ∘ last = id := funext hleft
    rw [heq, Set.image_id]
  refine ⟨inverse ∘ first, .comp hinverse hfirst, ?_⟩
  rw [Set.image_comp, hfirstimage, hback]

end MathlibExt.Geometry.Mobius
