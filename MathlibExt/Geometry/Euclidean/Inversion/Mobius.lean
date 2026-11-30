/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Topology.Compactification.OnePoint.Basic


/-!
# Möbius transformations of a one-point compactification

Let `E` be a real inner product space. A *Möbius transformation* of `OnePoint E` is any composite
of reflections in affine hyperplanes and inversions in spheres, each extended to the point at
infinity: a hyperplane reflection fixes it, and an inversion in a sphere of centre `a` exchanges
`a` with it. This file defines them as an inductive predicate
`MathlibExt.Geometry.Mobius.IsMobius`, shows that they are bijective, continuous in finite
dimension, and closed under inverses, and proves that they map generalised spheres to generalised
spheres.

The generalised spheres are described by the equation `a ‖x‖² - 2 ⟪b, x⟫ + c = 0` with
`‖b‖² > a c`, which is a Euclidean sphere when `a ≠ 0` and a hyperplane with `∞` adjoined when
`a = 0`
(`isCoefficientSphere_iff_generalizedSphere`). Writing a general inversion as a similarity
conjugated into the unit sphere reduces the preservation statement to the unit inversion and to
similarities, where the coefficients transform by explicit formulas.

The reflections and inversions of `E` itself are taken from Mathlib where possible:
`MathlibExt.Geometry.Mobius.sphereInversion` agrees with `EuclideanGeometry.inversion`
(`sphereInversion_eq_mathlib`), and its derivative and conformality come from Mathlib's calculus
of inversion.

## Main definitions

* `MathlibExt.Geometry.Mobius.planeReflection` and `MathlibExt.Geometry.Mobius.sphereInversion`:
  reflection in a hyperplane and inversion in a sphere.
* `MathlibExt.Geometry.Mobius.extendedPlaneReflection` and `extendedInversion`: their
  extensions to `OnePoint E`.
* `MathlibExt.Geometry.Mobius.IsMobius`: the Möbius transformations.
* `MathlibExt.Geometry.Mobius.sphereEquation`, `coefficientSphere` and `IsGeneralizedSphere`:
  the quadratic equation and the generalised spheres it cuts out.

## Main results

* `MathlibExt.Geometry.Mobius.IsMobius.bijective`, `IsMobius.exists_inverse` and
  `IsMobius.continuous`: Möbius transformations are bijective, invertible within the class, and
  continuous in finite dimension.
* `MathlibExt.Geometry.Mobius.isCoefficientSphere_iff_generalizedSphere`: the coefficient equation
  describes exactly the spheres and hyperplanes.
* `MathlibExt.Geometry.Mobius.IsMobius.preserves_coefficientSphere`: Möbius transformations map
  generalised spheres to generalised spheres.
* `MathlibExt.Geometry.Mobius.conformalAt_sphereInversion`: inversion is conformal away from the
  centre.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, GTM 149, §4.1 and §4.3.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace OnePoint RealInnerProductSpace Topology

namespace MathlibExt.Geometry.Mobius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- The affine hyperplane `{x | ⟪a, x⟫ = t}` with normal vector `a`. -/
noncomputable def hyperplane (a : E) (t : ℝ) : Set E := {x | ⟪a, x⟫_ℝ = t}

/-- Reflection of `E` in the hyperplane with unit normal `a` at level `t`. For `‖a‖ = 1` it
agrees with Mathlib's `EuclideanGeometry.reflection` in the affine hyperplane
`AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ` (`planeReflection_eq_reflection`). -/
noncomputable def planeReflection (a : E) (t : ℝ) (x : E) : E :=
  x + (2 * (t - ⟪a, x⟫_ℝ)) • a

private lemma unit_inner_self {a : E} (ha : ‖a‖ = 1) : ⟪a, a⟫_ℝ = 1 := by
  simp [ha]

private lemma inner_planeReflection {a : E} (ha : ‖a‖ = 1) (t : ℝ) (x : E) :
    ⟪a, planeReflection a t x⟫_ℝ = 2 * t - ⟪a, x⟫_ℝ := by
  simp only [planeReflection, inner_add_right, inner_smul_right, unit_inner_self ha]
  ring

/-- A point is fixed by the reflection exactly when it lies on the hyperplane. -/
theorem planeReflection_fixed_iff {a : E} (ha : ‖a‖ = 1) (t : ℝ) (x : E) :
    planeReflection a t x = x ↔ x ∈ hyperplane a t := by
  constructor
  · intro hx
    have h := inner_planeReflection ha t x
    rw [hx] at h
    change ⟪a, x⟫_ℝ = t
    linarith
  · intro hx
    change ⟪a, x⟫_ℝ = t at hx
    simp [planeReflection, hx]

/-- Reflection in a hyperplane is an involution. -/
theorem planeReflection_involutive {a : E} (ha : ‖a‖ = 1) (t : ℝ) :
    Function.Involutive (planeReflection a t) := by
  intro x
  simp only [planeReflection, inner_add_right, inner_smul_right, unit_inner_self ha]
  module

private lemma planeReflection_sub (a : E) (t : ℝ) (x y : E) :
    planeReflection a t x - planeReflection a t y =
      (x - y) - (2 * ⟪a, x - y⟫_ℝ) • a := by
  simp only [planeReflection, inner_sub_right]
  module

/-- Reflection in a hyperplane preserves distances. -/
theorem planeReflection_isometry {a : E} (ha : ‖a‖ = 1) (t : ℝ) :
    Isometry (planeReflection a t) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, planeReflection_sub]
  have hsq : ‖(x - y) - (2 * ⟪a, x - y⟫_ℝ) • a‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm (x - y) a, ha]
    ring
  nlinarith [norm_nonneg ((x - y) - (2 * ⟪a, x - y⟫_ℝ) • a), norm_nonneg (x - y)]

/-- The midpoint of a point and its reflection lies on the hyperplane. -/
theorem planeReflection_midpoint {a : E} (ha : ‖a‖ = 1) (t : ℝ) (x : E) :
    (1 / 2 : ℝ) • (x + planeReflection a t x) ∈ hyperplane a t := by
  change ⟪a, (1 / 2 : ℝ) • (x + planeReflection a t x)⟫_ℝ = t
  rw [inner_smul_right, inner_add_right, inner_planeReflection ha]
  ring



/-- Inversion in the sphere of centre `a` and radius `r`, in the form
`a + (r / ‖x - a‖)² • (x - a)`. It agrees with Mathlib's `EuclideanGeometry.inversion`. -/
noncomputable def sphereInversion (a : E) (r : ℝ) (x : E) : E :=
  a + (r / ‖x - a‖) ^ 2 • (x - a)

/-- `sphereInversion` is Mathlib's `EuclideanGeometry.inversion`. -/
lemma sphereInversion_eq_mathlib (a : E) (r : ℝ) :
    sphereInversion a r = EuclideanGeometry.inversion a r := by
  funext x
  simp [sphereInversion, EuclideanGeometry.inversion, dist_eq_norm, add_comm]

/-- The product of the distances of a point and its image from the centre is `r²`. -/
theorem sphereInversion_norm_mul {a x : E} (r : ℝ) (hx : x ≠ a) :
    ‖sphereInversion a r x - a‖ * ‖x - a‖ = r ^ 2 := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr hx
  rw [sphereInversion_eq_mathlib, ← dist_eq_norm,
    EuclideanGeometry.dist_inversion_center, ← dist_eq_norm]
  exact div_mul_cancel₀ _ hn

/-- A point off the centre is fixed by the inversion exactly when it lies on the sphere. -/
theorem sphereInversion_fixed_iff {a x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ a) :
    sphereInversion a r x = x ↔ x ∈ Metric.sphere a r := by
  rw [Metric.mem_sphere, dist_eq_norm]
  constructor
  · intro hfix
    have h := sphereInversion_norm_mul r hx
    rw [hfix] at h
    nlinarith [norm_nonneg (x - a)]
  · intro hs
    simp [sphereInversion, hs, div_self hr.ne', add_sub_cancel]

/-- Inversion in a sphere is an involution. -/
theorem sphereInversion_involutive {a : E} {r : ℝ} (hr : 0 < r) :
    Function.Involutive (sphereInversion a r) := by
  rw [sphereInversion_eq_mathlib]
  exact EuclideanGeometry.inversion_involutive a hr.ne'

/-- The distance between two images under inversion, in terms of the original distances. -/
theorem sphereInversion_dist {a x y : E} (r : ℝ) (hx : x ≠ a) (hy : y ≠ a) :
    dist (sphereInversion a r x) (sphereInversion a r y) =
      r ^ 2 * dist x y / (dist x a * dist y a) := by
  rw [sphereInversion_eq_mathlib,
    EuclideanGeometry.dist_inversion_inversion hx hy r]
  ring

private lemma sphereInversion_ne_center {a x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ a) :
    sphereInversion a r x ≠ a := by
  rw [sphereInversion_eq_mathlib]
  exact fun h => hx ((EuclideanGeometry.inversion_eq_center hr.ne').mp h)

/-- The derivative of a sphere inversion away from the centre: a positive multiple of a
reflection. -/
theorem sphereInversion_hasFDerivAt {a x : E} (r : ℝ) (hx : x ≠ a) :
    HasFDerivAt (sphereInversion a r)
      ((r / dist x a) ^ 2 • ((ℝ ∙ (x - a))ᗮ.reflection : E →L[ℝ] E)) x := by
  rw [sphereInversion_eq_mathlib]
  exact EuclideanGeometry.hasFDerivAt_inversion hx

/-- Inversion in a sphere is continuous away from the centre. -/
theorem sphereInversion_continuousAt {a x : E} (r : ℝ) (hx : x ≠ a) :
    ContinuousAt (sphereInversion a r) x := by
  rw [sphereInversion_eq_mathlib]
  exact continuousAt_const.inversion continuousAt_const continuousAt_id hx

private lemma planeReflection_linearPart {a : E} (ha : ‖a‖ = 1) (x : E) :
    ((ℝ ∙ a)ᗮ.reflection : E → E) x = planeReflection a 0 x := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [ha, planeReflection]
  module

/-- The derivative of a hyperplane reflection is the linear reflection. -/
theorem planeReflection_hasFDerivAt {a : E} (ha : ‖a‖ = 1) (t : ℝ) (x : E) :
    HasFDerivAt (planeReflection a t)
      ((ℝ ∙ a)ᗮ.reflection : E →L[ℝ] E) x := by
  have heq : planeReflection a t =
      fun y => ((ℝ ∙ a)ᗮ.reflection : E → E) y + (2 * t) • a := by
    funext y
    rw [planeReflection_linearPart ha]
    simp only [planeReflection]
    module
  rw [heq]
  exact ((ℝ ∙ a)ᗮ.reflection.toContinuousLinearEquiv.hasFDerivAt).add_const _

/-- The derivative of a sphere inversion is a positive multiple of an orthogonal map, so inversion
is conformal. -/
theorem sphereInversion_conformal_derivative {a x : E} {r : ℝ}
    (hr : 0 < r) (hx : x ≠ a) :
    ∃ scale : ℝ, 0 < scale ∧ ∃ orthogonal : E ≃ₗᵢ[ℝ] E,
      HasFDerivAt (sphereInversion a r) (scale • (orthogonal : E →L[ℝ] E)) x := by
  refine ⟨(r / dist x a) ^ 2, ?_, (ℝ ∙ (x - a))ᗮ.reflection,
    sphereInversion_hasFDerivAt r hx⟩
  exact sq_pos_of_pos (div_pos hr (dist_pos.mpr hx))

private noncomputable def planeReflectionHomeomorph {a : E} (ha : ‖a‖ = 1) (t : ℝ) : E ≃ₜ E where
  toFun := planeReflection a t
  invFun := planeReflection a t
  left_inv := planeReflection_involutive ha t
  right_inv := planeReflection_involutive ha t
  continuous_toFun := (planeReflection_isometry ha t).continuous
  continuous_invFun := (planeReflection_isometry ha t).continuous

/-- Reflection in a hyperplane, as a homeomorphism of the one-point compactification fixing the
point at infinity. -/
private noncomputable def extendedPlaneHomeomorph {a : E} (ha : ‖a‖ = 1) (t : ℝ) :
    OnePoint E ≃ₜ OnePoint E :=
  (planeReflectionHomeomorph ha t).onePointCongr

/-- Inversion in a sphere, extended to `OnePoint E` by exchanging the centre with the point at
infinity; it is a permutation when `0 < r`. -/
noncomputable def extendedInversion (a : E) (r : ℝ) : OnePoint E → OnePoint E := by
  classical
  exact fun z => z.elim (↑a) (fun x => if x = a then ∞ else ↑(sphereInversion a r x))

/-- The extended inversion is an involution. -/
theorem extendedInversion_involutive (a : E) {r : ℝ} (hr : 0 < r) :
    Function.Involutive (extendedInversion a r) := by
  classical
  intro z
  induction z using OnePoint.rec with
  | infty => simp [extendedInversion]
  | coe x =>
    by_cases hx : x = a
    · subst x
      simp [extendedInversion]
    · simp [extendedInversion, hx, sphereInversion_ne_center hr hx,
        sphereInversion_involutive hr x]

private theorem sphereInversion_tendsto_infinity [FiniteDimensional ℝ E] (a : E) (r : ℝ) :
    Tendsto (sphereInversion a r) (coclosedCompact E) (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : Tendsto (fun x : E => dist x a) (coclosedCompact E) atTop := by
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_dist_right_cocompact_atTop a
  have h := hdist.inv_tendsto_atTop.const_mul (r ^ 2)
  simpa only [sphereInversion_eq_mathlib, EuclideanGeometry.dist_inversion_center,
    div_eq_mul_inv, mul_zero, Pi.inv_apply] using h

private theorem extendedInversion_tendsto_center [FiniteDimensional ℝ E] (a : E)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : E => extendedInversion a r ↑x) (𝓝[≠] a) (𝓝 ∞) := by
  classical
  have hinv : Tendsto (sphereInversion a r) (𝓝[≠] a) (coclosedCompact E) := by
    rw [sphereInversion_eq_mathlib, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    exact EuclideanGeometry.tendsto_inversion_nhdsNE_center_cobounded hr.ne'
  have hlim := OnePoint.tendsto_coe_infty.comp hinv
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxa : x ≠ a := hx
  simp [extendedInversion, hxa]

private theorem extendedInversion_tendsto_infinity [FiniteDimensional ℝ E] (a : E) (r : ℝ) :
    Tendsto (fun x : E => extendedInversion a r ↑x) (coclosedCompact E) (𝓝 (↑a)) := by
  classical
  have hdist : Tendsto (fun x : E => dist x a) (coclosedCompact E) atTop := by
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_dist_right_cocompact_atTop a
  have hne : ∀ᶠ x : E in coclosedCompact E, x ≠ a := by
    filter_upwards [hdist.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    exact dist_pos.mp hx
  have hlim := OnePoint.continuous_coe.continuousAt.tendsto.comp
    (sphereInversion_tendsto_infinity a r)
  apply hlim.congr'
  filter_upwards [hne] with x hx
  simp [extendedInversion, hx]

/-- The extended inversion is continuous, including at the centre and at infinity. -/
theorem extendedInversion_continuous [FiniteDimensional ℝ E] (a : E)
    {r : ℝ} (hr : 0 < r) : Continuous (extendedInversion a r) := by
  classical
  rw [OnePoint.continuous_iff]
  constructor
  · simpa [extendedInversion] using extendedInversion_tendsto_infinity a r
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = a
    · subst x
      change Tendsto (fun x : E => extendedInversion a r ↑x) (𝓝 a)
        (𝓝 (extendedInversion a r ↑a))
      rw [← nhdsNE_sup_pure a, tendsto_sup]
      constructor
      · simpa [extendedInversion] using extendedInversion_tendsto_center a hr
      · exact tendsto_pure_nhds _ _
    · have hcontinuous : ContinuousAt
          (fun x : E => OnePoint.some (sphereInversion (E := E) a r x)) x :=
        OnePoint.continuous_coe.continuousAt.comp (sphereInversion_continuousAt r hx)
      apply hcontinuous.congr_of_eventuallyEq
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      have hya : y ≠ a := hy
      simp [extendedInversion, hya]

/-- A hyperplane reflection, extended to `OnePoint E` by fixing the point at infinity; it is a
permutation when `‖a‖ = 1`. -/
noncomputable def extendedPlaneReflection (a : E) (t : ℝ) : OnePoint E → OnePoint E :=
  OnePoint.map (planeReflection a t)

/-- Extended hyperplane reflections are involutions. -/
theorem extendedPlaneReflection_involutive {a : E} (ha : ‖a‖ = 1) (t : ℝ) :
    Function.Involutive (extendedPlaneReflection a t) := by
  intro x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    change (↑(planeReflection a t (planeReflection a t x)) : OnePoint E) = ↑x
    rw [planeReflection_involutive ha t]

/-- **Möbius transformations.** The maps of the one-point compactification of `E` generated by
reflections in hyperplanes and inversions in spheres, as an inductive predicate closed under
composition. -/
inductive IsMobius : (OnePoint E → OnePoint E) → Prop
  | identity : IsMobius id
  | plane (a : E) (t : ℝ) (ha : ‖a‖ = 1) : IsMobius (extendedPlaneReflection a t)
  | sphere (a : E) (r : ℝ) (hr : 0 < r) : IsMobius (extendedInversion a r)
  | comp {f g : OnePoint E → OnePoint E} : IsMobius f → IsMobius g → IsMobius (f ∘ g)

/-- A Möbius transformation is bijective. -/
theorem IsMobius.bijective {f : OnePoint E → OnePoint E} (hf : IsMobius f) :
    Function.Bijective f := by
  induction hf with
  | identity => exact Function.bijective_id
  | plane a t ha => exact (extendedPlaneReflection_involutive ha t).bijective
  | sphere a r hr => exact (extendedInversion_involutive a hr).bijective
  | comp hf hg ihf ihg => exact ihf.comp ihg

/-- The inverse of a Möbius transformation is again one. -/
theorem IsMobius.exists_inverse {f : OnePoint E → OnePoint E} (hf : IsMobius f) :
    ∃ g, IsMobius g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  induction hf with
  | identity => exact ⟨id, .identity, fun _ => rfl, fun _ => rfl⟩
  | plane a t ha =>
    exact ⟨extendedPlaneReflection a t, .plane a t ha,
      extendedPlaneReflection_involutive ha t, extendedPlaneReflection_involutive ha t⟩
  | sphere a r hr =>
    exact ⟨extendedInversion a r, .sphere a r hr,
      extendedInversion_involutive a hr, extendedInversion_involutive a hr⟩
  | @comp f g hf hg ihf ihg =>
    obtain ⟨fi, hfi, hfil, hfir⟩ := ihf
    obtain ⟨gi, hgi, hgil, hgir⟩ := ihg
    refine ⟨gi ∘ fi, .comp hgi hfi, ?_, ?_⟩
    · intro x
      change gi (fi (f (g x))) = x
      rw [hfil (g x), hgil x]
    · intro x
      change f (g (gi (fi x))) = x
      rw [hgir (fi x), hfir x]

/-- A dilation is the composite of two inversions in concentric spheres. -/
theorem dilation_as_two_inversions (k : ℝ) (hk : 0 < k) (x : E) (hx : x ≠ 0) :
    sphereInversion (0 : E) (Real.sqrt k) (sphereInversion 0 1 x) = k • x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdist := EuclideanGeometry.dist_inversion_center (0 : E) x 1
  simp only [← sphereInversion_eq_mathlib, dist_eq_norm, sub_zero, one_pow] at hdist
  rw [sphereInversion, zero_add, sub_zero, hdist]
  simp only [sphereInversion, sub_zero, zero_add, div_pow, Real.sq_sqrt hk.le,
    one_pow, smul_smul]
  have hcoef : (k / (1 / ‖x‖ ^ 2)) * (1 / ‖x‖ ^ 2) = k := by field_simp
  rw [hcoef]

/-- The quadratic equation `a ‖x‖² - 2 ⟪b, x⟫ + c = 0` cutting out a generalised sphere. -/
noncomputable def sphereEquation (leading : ℝ) (normal : E) (constant : ℝ) (x : E) : Prop :=
  leading * ‖x‖ ^ 2 - 2 * ⟪normal, x⟫_ℝ + constant = 0

/-- Inversion in the unit sphere turns the equation with coefficients `(a, b, c)` into the one with
the coefficients reversed. -/
theorem unitInversion_sphereEquation (leading : ℝ) (normal : E) (constant : ℝ)
    (x : E) (hx : x ≠ 0) :
    sphereEquation constant normal leading (sphereInversion 0 1 x) ↔
      sphereEquation leading normal constant x := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have heq : constant * ‖sphereInversion (0 : E) 1 x‖ ^ 2 -
      2 * ⟪normal, sphereInversion 0 1 x⟫_ℝ + leading =
      (leading * ‖x‖ ^ 2 - 2 * ⟪normal, x⟫_ℝ + constant) / ‖x‖ ^ 2 := by
    simp only [sphereInversion, sub_zero, zero_add, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right, div_pow, one_pow]
    field_simp
    ring
  unfold sphereEquation
  rw [heq, div_eq_zero_iff]
  simp [hn]

/-- A Möbius transformation of a finite-dimensional space is continuous. -/
theorem IsMobius.continuous [FiniteDimensional ℝ E] {f : OnePoint E → OnePoint E}
    (hf : IsMobius f) : Continuous f := by
  induction hf with
  | identity => exact continuous_id
  | plane a t ha =>
    exact extendedPlaneHomeomorph ha t |>.continuous
  | sphere a r hr =>
    exact extendedInversion_continuous a hr
  | comp hf hg ihf ihg => exact ihf.comp ihg

/-- A Möbius transformation of a finite-dimensional space, as a homeomorphism. -/
noncomputable def IsMobius.homeomorph [FiniteDimensional ℝ E] {f : OnePoint E → OnePoint E}
    (hf : IsMobius f) : OnePoint E ≃ₜ OnePoint E := by
  let g := hf.exists_inverse.choose
  have hspec := hf.exists_inverse.choose_spec
  exact {
    toFun := f
    invFun := g
    left_inv := hspec.2.1
    right_inv := hspec.2.2
    continuous_toFun := hf.continuous
    continuous_invFun := hspec.1.continuous }

/-- The subset of `OnePoint E` cut out by `a ‖x‖² - 2 ⟪b, x⟫ + c = 0`, together with the point at
infinity exactly when `a = 0`. Under the nondegeneracy condition `‖b‖² > a c` of
`IsCoefficientSphere` it is a Euclidean sphere for `a ≠ 0` and a hyperplane with `∞` adjoined for
`a = 0`; without that condition it can degenerate, for example to all of `OnePoint E`
(coefficients `0, 0, 0`), to `{∞}` (`0, 0, 1`), to the empty set (`1, 0, 1`) or to a single
finite point (`1, 0, 0`). -/
noncomputable def coefficientSphere (leading : ℝ) (normal : E) (constant : ℝ) : Set (OnePoint E) :=
  {z | z.elim (leading = 0) (sphereEquation leading normal constant)}

/-- A set of points of `OnePoint E` is a *coefficient sphere* when it is `coefficientSphere a b c`
for coefficients with `‖b‖² > a c`. -/
noncomputable def IsCoefficientSphere (points : Set (OnePoint E)) : Prop :=
  ∃ leading normal constant, ‖normal‖ ^ 2 > leading * constant ∧
    points = coefficientSphere leading normal constant

/-- The image of a coefficient sphere under the unit inversion is the coefficient sphere with the
leading and constant coefficients exchanged. -/
theorem unitInversion_coefficientSphere_image (leading : ℝ) (normal : E) (constant : ℝ) :
    extendedInversion (0 : E) 1 '' coefficientSphere leading normal constant =
      coefficientSphere constant normal leading := by
  classical
  have hmem (z : OnePoint E) :
      extendedInversion (0 : E) 1 z ∈ coefficientSphere constant normal leading ↔
        z ∈ coefficientSphere leading normal constant := by
    induction z using OnePoint.rec with
    | infty => simp [extendedInversion, coefficientSphere, sphereEquation]
    | coe x =>
      by_cases hx : x = 0
      · subst x
        simp [extendedInversion, coefficientSphere, sphereEquation]
      · simp only [extendedInversion, OnePoint.elim_some, ite_eq_right hx,
          coefficientSphere, Set.mem_ofPred_eq, OnePoint.elim_some]
        exact unitInversion_sphereEquation leading normal constant x hx
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    refine ⟨extendedInversion 0 1 y, ?_,
      extendedInversion_involutive 0 (by norm_num : (0 : ℝ) < 1) y⟩
    apply (hmem _).mp
    simpa only [extendedInversion_involutive 0 (by norm_num : (0 : ℝ) < 1) y] using hy

/-- The unit inversion maps coefficient spheres to coefficient spheres. -/
theorem unitInversion_preserves_coefficientSphere {points : Set (OnePoint E)}
    (hpoints : IsCoefficientSphere points) :
    IsCoefficientSphere (extendedInversion (0 : E) 1 '' points) := by
  obtain ⟨leading, normal, constant, hdisc, rfl⟩ := hpoints
  refine ⟨constant, normal, leading, ?_, ?_⟩
  · simpa only [mul_comm] using hdisc
  · exact unitInversion_coefficientSphere_image leading normal constant

/-- A Euclidean sphere is a coefficient sphere. -/
theorem coefficientSphere_euclideanSphere (a : E) (r : ℝ) (hr : 0 < r) :
    coefficientSphere 1 a (‖a‖ ^ 2 - r ^ 2) =
      OnePoint.some '' Metric.sphere a r := by
  classical
  ext z
  induction z using OnePoint.rec with
  | infty => simp [coefficientSphere]
  | coe x =>
    simp only [coefficientSphere, OnePoint.elim_some, Set.mem_ofPred_eq,
      OnePoint.coe_injective.mem_set_image, sphereEquation, one_mul, Metric.mem_sphere,
      dist_eq_norm]
    have hnorm := norm_sub_sq_real x a
    rw [real_inner_comm a x] at hnorm
    constructor
    · intro hx
      have hsq : ‖x - a‖ ^ 2 = r ^ 2 := by linarith
      nlinarith [norm_nonneg (x - a)]
    · intro hx
      rw [hx] at hnorm
      linarith

/-- A hyperplane is a coefficient sphere, with vanishing leading coefficient. -/
theorem coefficientSphere_hyperplane (a : E) (t : ℝ) (x : E) :
    (x : OnePoint E) ∈ coefficientSphere 0 a (2 * t) ↔ x ∈ hyperplane a t := by
  simp only [coefficientSphere, Set.mem_ofPred_eq, OnePoint.elim_some,
    sphereEquation, zero_mul, hyperplane]
  constructor <;> intro h <;> linarith

/-- The map `x ↦ a + r • x` of `E`, a positive scaling followed by a translation. -/
noncomputable def sphereSimilarity (a : E) (r : ℝ) (hr : 0 < r) : E ≃ₜ E where
  toFun x := a + r • x
  invFun x := (1 / r) • (x - a)
  left_inv x := by simp [smul_smul, hr.ne']
  right_inv x := by simp [smul_smul, hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Inversion in a sphere is a similarity composed with inversion in the unit sphere. -/
theorem sphereInversion_similarity (a : E) (r : ℝ) (hr : 0 < r) (x : E) :
    sphereInversion a r x =
      sphereSimilarity a r hr (sphereInversion 0 1 ((sphereSimilarity a r hr).symm x)) := by
  by_cases hx : x = a
  · subst x
    simp [sphereSimilarity, sphereInversion]
  · have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    change a + (r / ‖x - a‖) ^ 2 • (x - a) =
      a + r • sphereInversion 0 1 ((1 / r) • (x - a))
    simp only [sphereInversion, sub_zero, zero_add, norm_smul, Real.norm_eq_abs,
      abs_div, abs_one, abs_of_pos hr, smul_smul]
    congr 1
    congr 1
    field_simp [hr.ne', hn]

/-- The extended inversion in a sphere is the unit inversion conjugated by a similarity. -/
theorem extendedInversion_similarity (a : E) (r : ℝ) (hr : 0 < r) :
    extendedInversion a r =
      (sphereSimilarity a r hr).onePointCongr ∘ extendedInversion (0 : E) 1 ∘
        (sphereSimilarity a r hr).onePointCongr.symm := by
  classical
  funext z
  induction z using OnePoint.rec with
  | infty => simp [extendedInversion, sphereSimilarity, Function.comp_def,
      Homeomorph.onePointCongr]
  | coe x =>
    by_cases hx : x = a
    · subst x
      simp [extendedInversion, sphereSimilarity, Function.comp_def,
        Homeomorph.onePointCongr]
    · have hs : (sphereSimilarity a r hr).symm x ≠ 0 := by
        change (1 / r) • (x - a) ≠ 0
        exact smul_ne_zero (one_div_ne_zero hr.ne') (sub_ne_zero.mpr hx)
      change (if x = a then ∞ else ↑(sphereInversion a r x)) =
        OnePoint.map (sphereSimilarity a r hr)
          (if (sphereSimilarity a r hr).symm x = 0 then ∞ else
            ↑(sphereInversion 0 1 ((sphereSimilarity a r hr).symm x)))
      rw [ite_eq_right hx, ite_eq_right hs, OnePoint.map_some]
      exact congrArg OnePoint.some (sphereInversion_similarity a r hr x)

private theorem coefficientSphere_nonzero_leading (leading : ℝ) (normal : E) (constant : ℝ)
    (hlead : leading ≠ 0) (hdisc : 0 < ‖normal‖ ^ 2 - leading * constant) :
    coefficientSphere leading normal constant =
      OnePoint.some '' Metric.sphere ((1 / leading) • normal)
        (Real.sqrt (‖normal‖ ^ 2 - leading * constant) / |leading|) := by
  classical
  let radius := Real.sqrt (‖normal‖ ^ 2 - leading * constant) / |leading|
  have hradius : 0 < radius := div_pos (Real.sqrt_pos.mpr hdisc) (abs_pos.mpr hlead)
  have hsquare : radius ^ 2 = (‖normal‖ ^ 2 - leading * constant) / leading ^ 2 := by
    simp only [radius, div_pow, Real.sq_sqrt hdisc.le, sq_abs]
  ext z
  induction z using OnePoint.rec with
  | infty => simp [coefficientSphere, hlead]
  | coe x =>
    simp only [coefficientSphere, OnePoint.elim_some, Set.mem_ofPred_eq,
      OnePoint.coe_injective.mem_set_image, sphereEquation, Metric.mem_sphere, dist_eq_norm]
    change leading * ‖x‖ ^ 2 - 2 * ⟪normal, x⟫_ℝ + constant = 0 ↔
      ‖x - (1 / leading) • normal‖ = radius
    have hid : leading ^ 2 * (‖x - (1 / leading) • normal‖ ^ 2 - radius ^ 2) =
        leading * (leading * ‖x‖ ^ 2 - 2 * ⟪normal, x⟫_ℝ + constant) := by
      rw [hsquare, norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      rw [real_inner_comm normal x]
      field_simp [hlead]
      ring
    constructor
    · intro heq
      rw [heq, mul_zero] at hid
      have hq : ‖x - (1 / leading) • normal‖ ^ 2 = radius ^ 2 := by
        have := (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hlead)
        exact sub_eq_zero.mp this
      nlinarith [norm_nonneg (x - (1 / leading) • normal)]
    · intro heq
      rw [heq, sub_self, mul_zero] at hid
      exact (mul_eq_zero.mp hid.symm).resolve_left hlead

private theorem coefficientSphere_zero_leading_normalized (normal : E) (constant : ℝ)
    (hnormal : normal ≠ 0) (x : E) :
    (x : OnePoint E) ∈ coefficientSphere 0 normal constant ↔
      x ∈ hyperplane ((1 / ‖normal‖) • normal) (constant / (2 * ‖normal‖)) := by
  have hn : ‖normal‖ ≠ 0 := norm_ne_zero_iff.mpr hnormal
  simp only [coefficientSphere, Set.mem_ofPred_eq, OnePoint.elim_some,
    sphereEquation, zero_mul, hyperplane, real_inner_smul_left]
  constructor <;> intro h
  · field_simp [hn]
    linarith
  · field_simp [hn] at h
    linarith

/-- The image of a coefficient sphere under a similarity, with explicit coefficients. -/
theorem sphereSimilarity_coefficientSphere_image (a : E) (r : ℝ) (hr : 0 < r)
    (leading : ℝ) (normal : E) (constant : ℝ) :
    (sphereSimilarity a r hr).onePointCongr '' coefficientSphere leading normal constant =
      coefficientSphere leading (leading • a + r • normal)
        (leading * ‖a‖ ^ 2 + 2 * r * ⟪normal, a⟫_ℝ + constant * r ^ 2) := by
  have hmem (z : OnePoint E) :
      (sphereSimilarity a r hr).onePointCongr z ∈
        coefficientSphere leading (leading • a + r • normal)
          (leading * ‖a‖ ^ 2 + 2 * r * ⟪normal, a⟫_ℝ + constant * r ^ 2) ↔
        z ∈ coefficientSphere leading normal constant := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      change sphereEquation leading (leading • a + r • normal)
          (leading * ‖a‖ ^ 2 + 2 * r * ⟪normal, a⟫_ℝ + constant * r ^ 2) (a + r • x) ↔
        sphereEquation leading normal constant x
      have hid : leading * ‖a + r • x‖ ^ 2 -
          2 * ⟪leading • a + r • normal, a + r • x⟫_ℝ +
          (leading * ‖a‖ ^ 2 + 2 * r * ⟪normal, a⟫_ℝ + constant * r ^ 2) =
          r ^ 2 * (leading * ‖x‖ ^ 2 - 2 * ⟪normal, x⟫_ℝ + constant) := by
        rw [norm_add_sq_real]
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left,
          inner_add_right, real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      unfold sphereEquation
      rw [hid, mul_eq_zero]
      simp [hr.ne']
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    refine ⟨(sphereSimilarity a r hr).onePointCongr.symm y, ?_, ?_⟩
    · apply (hmem _).mp
      rw [(sphereSimilarity a r hr).onePointCongr.apply_symm_apply]
      exact hy
    · exact (sphereSimilarity a r hr).onePointCongr.apply_symm_apply y

private theorem sphereSimilarity_coefficient_discriminant (a : E) (r leading constant : ℝ)
    (normal : E) :
    ‖leading • a + r • normal‖ ^ 2 - leading *
      (leading * ‖a‖ ^ 2 + 2 * r * ⟪normal, a⟫_ℝ + constant * r ^ 2) =
      r ^ 2 * (‖normal‖ ^ 2 - leading * constant) := by
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    inner_smul_right]
  rw [real_inner_comm normal a]
  ring

/-- Similarities map coefficient spheres to coefficient spheres. -/
theorem sphereSimilarity_preserves_coefficientSphere (a : E) (r : ℝ) (hr : 0 < r)
    {points : Set (OnePoint E)} (hpoints : IsCoefficientSphere points) :
    IsCoefficientSphere ((sphereSimilarity a r hr).onePointCongr '' points) := by
  obtain ⟨leading, normal, constant, hdisc, rfl⟩ := hpoints
  refine ⟨leading, leading • a + r • normal,
    leading * ‖a‖ ^ 2 + 2 * r * ⟪normal, a⟫_ℝ + constant * r ^ 2, ?_, ?_⟩
  · have hpositive : 0 < r ^ 2 * (‖normal‖ ^ 2 - leading * constant) :=
      mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hdisc)
    rw [← sphereSimilarity_coefficient_discriminant a r leading constant normal] at hpositive
    exact sub_pos.mp hpositive
  · exact sphereSimilarity_coefficientSphere_image a r hr leading normal constant

/-- Orthogonal maps send coefficient spheres to coefficient spheres. -/
theorem orthogonal_preserves_coefficientSphere (orthogonal : E ≃ₗᵢ[ℝ] E)
    {points : Set (OnePoint E)} (hpoints : IsCoefficientSphere points) :
    IsCoefficientSphere (OnePoint.map orthogonal '' points) := by
  obtain ⟨leading, normal, constant, hdisc, rfl⟩ := hpoints
  refine ⟨leading, orthogonal normal, constant, ?_, ?_⟩
  · simpa only [orthogonal.norm_map] using hdisc
  · have hmem (z : OnePoint E) :
        OnePoint.map orthogonal z ∈ coefficientSphere leading (orthogonal normal) constant ↔
          z ∈ coefficientSphere leading normal constant := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe x =>
        change sphereEquation leading (orthogonal normal) constant (orthogonal x) ↔
          sphereEquation leading normal constant x
        simp only [sphereEquation, orthogonal.norm_map, orthogonal.inner_map_map]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
    · intro hy
      refine ⟨OnePoint.map orthogonal.symm y, ?_, ?_⟩
      · apply (hmem _).mp
        have heq : OnePoint.map orthogonal (OnePoint.map orthogonal.symm y) = y := by
          induction y using OnePoint.rec with
          | infty => rfl
          | coe x => simp
        simpa only [heq] using hy
      · induction y using OnePoint.rec with
        | infty => rfl
        | coe x => simp

/-- The inverse of a similarity, as a similarity. -/
theorem sphereSimilarity_inverse (a : E) (r : ℝ) (hr : 0 < r) :
    (sphereSimilarity a r hr).onePointCongr.symm =
      (sphereSimilarity ((-1 / r) • a) (1 / r) (one_div_pos.mpr hr)).onePointCongr := by
  apply Homeomorph.ext
  intro z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    change (↑((1 / r) • (x - a)) : OnePoint E) = ↑((-1 / r) • a + (1 / r) • x)
    congr 1
    module

/-- Inversion in any sphere maps coefficient spheres to coefficient spheres. -/
theorem sphereInversion_preserves_coefficientSphere (a : E) (r : ℝ) (hr : 0 < r)
    {points : Set (OnePoint E)} (hpoints : IsCoefficientSphere points) :
    IsCoefficientSphere (extendedInversion a r '' points) := by
  rw [extendedInversion_similarity a r hr]
  simp only [Set.image_comp]
  apply sphereSimilarity_preserves_coefficientSphere a r hr
  apply unitInversion_preserves_coefficientSphere
  rw [sphereSimilarity_inverse a r hr]
  exact sphereSimilarity_preserves_coefficientSphere ((-1 / r) • a)
    (1 / r) (one_div_pos.mpr hr) hpoints

/-- An extended hyperplane reflection is an orthogonal map composed with a translation. -/
theorem extendedPlaneReflection_similarity {a : E} (ha : ‖a‖ = 1) (t : ℝ) :
    extendedPlaneReflection a t =
      (sphereSimilarity ((2 * t) • a) 1 (by norm_num)).onePointCongr ∘
        OnePoint.map ((ℝ ∙ a)ᗮ.reflection : E → E) := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    change (↑(planeReflection a t x) : OnePoint E) =
      ↑((2 * t) • a + (1 : ℝ) • ((ℝ ∙ a)ᗮ.reflection x))
    rw [planeReflection_linearPart ha]
    congr 1
    simp only [planeReflection, one_smul]
    module

/-- **Möbius maps preserve generalised spheres.** The image of a coefficient sphere under a Möbius
transformation is a coefficient sphere. -/
theorem IsMobius.preserves_coefficientSphere {f : OnePoint E → OnePoint E}
    (hf : IsMobius f) {points : Set (OnePoint E)} (hpoints : IsCoefficientSphere points) :
    IsCoefficientSphere (f '' points) := by
  induction hf generalizing points with
  | identity => simpa using hpoints
  | plane a t ha =>
    rw [extendedPlaneReflection_similarity ha t, Set.image_comp]
    exact sphereSimilarity_preserves_coefficientSphere ((2 * t) • a) 1 (by norm_num)
      (orthogonal_preserves_coefficientSphere (ℝ ∙ a)ᗮ.reflection hpoints)
  | sphere a r hr => exact sphereInversion_preserves_coefficientSphere a r hr hpoints
  | comp hf hg ihf ihg =>
    rw [Set.image_comp]
    exact ihf (ihg hpoints)

/-- A generalised sphere: a Euclidean sphere or a hyperplane. -/
noncomputable def IsGeneralizedSphere (points : Set (OnePoint E)) : Prop :=
  (∃ a r, 0 < r ∧ points = OnePoint.some '' Metric.sphere a r) ∨
    ∃ a t, ‖a‖ = 1 ∧ points = insert ∞ (OnePoint.some '' hyperplane a t)

private theorem normalized_normal_unit (normal : E) (hnormal : normal ≠ 0) :
    ‖(1 / ‖normal‖) • normal‖ = 1 := by
  have hn : ‖normal‖ ≠ 0 := norm_ne_zero_iff.mpr hnormal
  simp [norm_smul, hn]

/-- The coefficient spheres are exactly the generalised spheres. -/
theorem isCoefficientSphere_iff_generalizedSphere (points : Set (OnePoint E)) :
    IsCoefficientSphere points ↔ IsGeneralizedSphere points := by
  constructor
  · rintro ⟨leading, normal, constant, hdisc, rfl⟩
    by_cases hlead : leading = 0
    · subst leading
      have hnormal : normal ≠ 0 := by
        intro hzero
        simp [hzero] at hdisc
      right
      refine ⟨(1 / ‖normal‖) • normal, constant / (2 * ‖normal‖),
        normalized_normal_unit normal hnormal, ?_⟩
      ext z
      induction z using OnePoint.rec with
      | infty => simp [coefficientSphere]
      | coe x =>
        rw [coefficientSphere_zero_leading_normalized normal constant hnormal x]
        simp [OnePoint.coe_injective.mem_set_image]
    · left
      refine ⟨(1 / leading) • normal,
        Real.sqrt (‖normal‖ ^ 2 - leading * constant) / |leading|,
        div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hdisc)) (abs_pos.mpr hlead), ?_⟩
      exact coefficientSphere_nonzero_leading leading normal constant hlead (sub_pos.mpr hdisc)
  · intro hpoints
    rcases hpoints with ⟨a, r, hr, rfl⟩ | ⟨a, t, ha, rfl⟩
    · refine ⟨1, a, ‖a‖ ^ 2 - r ^ 2, ?_, ?_⟩
      · nlinarith [sq_pos_of_pos hr]
      · exact (coefficientSphere_euclideanSphere a r hr).symm
    · refine ⟨0, a, 2 * t, by simp [ha], ?_⟩
      ext z
      induction z using OnePoint.rec with
      | infty => simp [coefficientSphere]
      | coe x =>
        rw [coefficientSphere_hyperplane]
        simp [OnePoint.coe_injective.mem_set_image]

/-- Reflections in equal subspaces agree. -/
private theorem reflection_congr (K K' : Submodule ℝ E) [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] (h : K = K') (v : E) : K.reflection v = K'.reflection v := by
  subst h; rfl

set_option linter.style.haveILetI false in
/-- **Hyperplane reflection is Mathlib's affine reflection.** For a unit normal `a`, the map
`planeReflection a t` is `EuclideanGeometry.reflection` in the affine hyperplane through `t • a`
with direction `(ℝ ∙ a)ᗮ`. -/
theorem planeReflection_eq_reflection {a : E} (ha : ‖a‖ = 1) (t : ℝ) (x : E) :
    letI : (AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ).direction.HasOrthogonalProjection := by
      rw [AffineSubspace.direction_mk']; infer_instance
    planeReflection a t x =
      EuclideanGeometry.reflection (AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ) x := by
  letI : (AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ).direction.HasOrthogonalProjection := by
      rw [AffineSubspace.direction_mk']; infer_instance
  rw [EuclideanGeometry.reflection_apply_of_mem _ x (AffineSubspace.self_mem_mk' _ _),
    reflection_congr _ _ (AffineSubspace.direction_mk' _ _), Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [planeReflection, vsub_eq_sub, vadd_eq_add, ha, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  module

/-- **Inversion is conformal.** Away from the centre, inversion in a sphere is conformal at each
point, in Mathlib's sense. -/
theorem conformalAt_sphereInversion {a x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ a) :
    ConformalAt (sphereInversion a r) x := by
  obtain ⟨scale, hscale, o, hderiv⟩ := sphereInversion_conformal_derivative hr hx
  exact ⟨_, hderiv, scale, hscale.ne', o.toLinearIsometry, rfl⟩

end MathlibExt.Geometry.Mobius
