/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Great circles of a round sphere

Let `γ` be a `C²` curve in `EuclideanSpace ℝ (Fin (n + 1))` that stays on the sphere of radius
`R > 0` about the origin. Say that `γ` *has radial acceleration*
(`MathlibExt.Geometry.SphereGreatCircles.HasRadialAcceleration`) if `γ'' t` is always a multiple
of the position vector `γ t`, equivalently orthogonal to the tangent hyperplane of the sphere at
`γ t`. This file proves that the curves with radial acceleration and nonzero initial velocity are
exactly the curves `t ↦ (cos (a t)) p + (sin (a t)) w` with `a ≠ 0` and `p`, `w` orthogonal of
norm `R`, and that the image of such a curve is a great circle — the intersection of the sphere
with a plane through the origin — with every great circle arising this way.

The statements are extrinsic. Lee's Proposition 5.27 characterises the geodesics of the round
sphere; this file proves the extrinsic classification of curves with radial acceleration as
explicit great-circle curves, and that their images are great circles. For a Riemannian metric a
geodesic is a curve with vanishing covariant acceleration, which for the round sphere as a
submanifold of Euclidean space is the condition used here, but neither Mathlib nor ATLAS equips
the sphere with a Riemannian metric or a Levi-Civita connection, so nothing is stated in terms of
`Manifold.IsGeodesicVelocityCurve`. Note also that `deriv` is `0` where a function is not
differentiable, so `HasRadialAcceleration` holds trivially at every time where the derivative
function `deriv γ` is not differentiable. This is a condition on `deriv γ`, not on `γ`: where `γ`
itself is not differentiable, `deriv γ` takes the value `0` there but may still be differentiable,
with a derivative off the line through `γ t`.

## Main definitions

* `MathlibExt.Geometry.SphereGreatCircles.tangentSubspace x`: the tangent hyperplane at `x`, the
  orthogonal complement of `ℝ ∙ x`.
* `MathlibExt.Geometry.SphereGreatCircles.HasRadialAcceleration γ`: `γ'' t ∈ ℝ ∙ γ t` for all
  `t`.
* `MathlibExt.Geometry.SphereGreatCircles.greatCircleCurve p w a`:
  `t ↦ (cos (a t)) p + (sin (a t)) w`.
* `MathlibExt.Geometry.SphereGreatCircles.greatCircleSet R P`: the intersection of the sphere of
  radius `R` with a subspace `P`.

## Main results

* `MathlibExt.Geometry.SphereGreatCircles.greatCircleCurve_spec`: for a point `p` of the sphere and
  a nonzero tangent vector `v` at `p`, an explicit curve with initial data `(p, v)` on the sphere
  that has radial acceleration, constant speed, is periodic, and runs in a great circle.
* `MathlibExt.Geometry.SphereGreatCircles.eq_greatCircleCurve`: conversely, every `C²` curve on
  the sphere with radial acceleration and nonzero initial velocity is such a curve, with explicit
  `a > 0` and `w`.
* `MathlibExt.Geometry.SphereGreatCircles.range_greatCircleCurve` and
  `exists_greatCircleCurve_range_eq`: the image of such a curve is a great circle, and every great
  circle arises this way.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Proposition 5.27, which
  characterises the geodesics of the round sphere.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.Geometry.SphereGreatCircles

variable {n : ℕ} {R : ℝ}

private theorem mem_sphere_norm (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R ↔ ‖x‖ = R := by
  simp

/-- The tangent hyperplane at a point `x` of a sphere centred at the origin: the orthogonal
complement of the line through `x`. Mathlib's `range_mfderiv_coe_sphere` identifies this with the
range of the differential of the inclusion of the unit sphere. -/
noncomputable def tangentSubspace (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ℝ ∙ x)ᗮ

/-- A vector lies in `tangentSubspace x` exactly when it is orthogonal to `x`. -/
theorem mem_tangentSubspace (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    v ∈ tangentSubspace x ↔ ⟪x, v⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- A curve in `EuclideanSpace ℝ (Fin (n + 1))` *has radial acceleration* if at every time its
second derivative is a multiple of its position vector, equivalently orthogonal to
`tangentSubspace (γ t)`. Background, not proved here: for a twice-differentiable curve on a sphere
centred at the origin this is the extrinsic form of the geodesic equation (see the module overview).
Since `deriv` is `0` where a function is not differentiable, the outer derivative defaults to `0`,
and the condition holds trivially, at every time where the derivative function `deriv γ` is not
differentiable; nondifferentiability of `γ` itself does not force this. -/
def HasRadialAcceleration (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ t, deriv (fun s ↦ deriv γ s) t ∈ ℝ ∙ γ t

/-- The intersection of the sphere of radius `R` about the origin with a linear subspace `P`; for
a plane `P` this is a great circle. -/
noncomputable def greatCircleSet (R : ℝ) (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ ↑P

/-- The curve `t ↦ (cos (a t)) p + (sin (a t)) w`. For `R > 0` and `p` and `w` orthogonal of norm
`R` it runs along the great circle cut out of the sphere of radius `R` by the plane they span, with
signed angular velocity `a` (angular speed `|a|`). -/
noncomputable def greatCircleCurve (p w : EuclideanSpace ℝ (Fin (n + 1)))
    (a t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  Real.cos (a * t) • p + Real.sin (a * t) • w

/-- For `R > 0`, if `p` and `w` are orthogonal of norm `R`, the curve `greatCircleCurve p w a` stays
on the sphere of radius `R` about the origin. -/
theorem greatCircleCurve_mem_sphere
    (hR : 0 < R) {p w : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = R)
    (hw : ‖w‖ = R) (horth : inner ℝ p w = 0) (a t : ℝ) :
    greatCircleCurve p w a t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
  rw [mem_sphere_norm]
  have hsq : ‖greatCircleCurve p w a t‖ ^ 2 = R ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [greatCircleCurve, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hp, hw, horth]
    rw [show inner ℝ w p = 0 from by rw [real_inner_comm]; exact horth]
    have htrig : Real.cos (a * t) ^ 2 + Real.sin (a * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (a * t)
    nlinarith [htrig]
  calc ‖greatCircleCurve p w a t‖
      = Real.sqrt (‖greatCircleCurve p w a t‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (R ^ 2) := by rw [hsq]
    _ = R := Real.sqrt_sq hR.le

/-- The curve `greatCircleCurve p w a` is smooth. -/
theorem contDiff_greatCircleCurve
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    ContDiff ℝ ∞ (fun t => greatCircleCurve p w a t) := by
  have hcos : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (a * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (a * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (a * t) • p) :=
    hcos.smul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (a * t) • w) :=
    hsin.smul contDiff_const
  exact h1.add h2

/-- The derivative of `greatCircleCurve p w a` at `t` is
`(-a sin (a t)) p + (a cos (a t)) w`. -/
theorem hasDerivAt_greatCircleCurve
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a t : ℝ) :
    HasDerivAt (fun s => greatCircleCurve p w a s)
      ((-a * Real.sin (a * t)) • p + (a * Real.cos (a * t)) • w) t := by
  have hmul : HasDerivAt (fun s : ℝ => a * s) a t := by
    have h := (hasDerivAt_id t).const_mul a
    simpa using h
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (a * s) • p)
      ((-Real.sin (a * t) * a) • p) t :=
    ((Real.hasDerivAt_cos (a * t)).comp t hmul).smul_const p
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (a * s) • w)
      ((Real.cos (a * t) * a) • w) t :=
    ((Real.hasDerivAt_sin (a * t)).comp t hmul).smul_const w
  have h := hcos.add hsin
  have hscalar1 : (-Real.sin (a * t) * a) = -a * Real.sin (a * t) := by ring
  have hscalar2 : (Real.cos (a * t) * a) = a * Real.cos (a * t) := by ring
  rw [hscalar1, hscalar2] at h
  exact h

/-- The velocity of `greatCircleCurve p w a`, as an equation for `deriv`. -/
theorem deriv_greatCircleCurve
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a t : ℝ) :
    deriv (fun s => greatCircleCurve p w a s) t =
      (-a * Real.sin (a * t)) • p + (a * Real.cos (a * t)) • w :=
  (hasDerivAt_greatCircleCurve p w a t).deriv

/-- The acceleration of `greatCircleCurve p w a` is `-a²` times its position. -/
theorem deriv_deriv_greatCircleCurve
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a t : ℝ) :
    deriv (fun s => deriv (fun u => greatCircleCurve p w a u) s) t =
      (-(a ^ 2)) • greatCircleCurve p w a t := by
  have hfun : (fun s => deriv (fun u => greatCircleCurve p w a u) s) =
      fun s => (-a * Real.sin (a * s)) • p + (a * Real.cos (a * s)) • w :=
    funext fun s => deriv_greatCircleCurve p w a s
  rw [hfun]
  have hmul : HasDerivAt (fun s : ℝ => a * s) a t := by
    have h := (hasDerivAt_id t).const_mul a
    simpa using h
  have h1 : HasDerivAt (fun s : ℝ => (-a * Real.sin (a * s)) • p)
      ((-a * (Real.cos (a * t) * a)) • p) t := by
    have hs : HasDerivAt (fun s : ℝ => -a * Real.sin (a * s))
        (-a * (Real.cos (a * t) * a)) t := by
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (a * s))
          (Real.cos (a * t) * a) t :=
        (Real.hasDerivAt_sin (a * t)).comp t hmul
      exact hsin.const_mul (-a)
    exact hs.smul_const p
  have h2 : HasDerivAt (fun s : ℝ => (a * Real.cos (a * s)) • w)
      ((a * (-Real.sin (a * t) * a)) • w) t := by
    have hs : HasDerivAt (fun s : ℝ => a * Real.cos (a * s))
        (a * (-Real.sin (a * t) * a)) t := by
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (a * s))
          (-Real.sin (a * t) * a) t :=
        (Real.hasDerivAt_cos (a * t)).comp t hmul
      exact hcos.const_mul a
    exact hs.smul_const w
  have h := h1.add h2
  have hder : deriv (fun s => (-a * Real.sin (a * s)) • p +
        (a * Real.cos (a * s)) • w) t =
      (-a * (Real.cos (a * t) * a)) • p + (a * (-Real.sin (a * t) * a)) • w :=
    h.deriv
  rw [hder]
  change (-a * (Real.cos (a * t) * a)) • p + (a * (-Real.sin (a * t) * a)) • w =
    (-(a ^ 2)) • (Real.cos (a * t) • p + Real.sin (a * t) • w)
  rw [smul_add]
  simp only [smul_smul]
  module

private theorem greatCircleCurve_zero
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    greatCircleCurve p w a 0 = p := by
  simp [greatCircleCurve]

private theorem deriv_greatCircleCurve_zero
    (p w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    deriv (fun s => greatCircleCurve p w a s) 0 = a • w := by
  rw [deriv_greatCircleCurve]
  simp

/-- For `R > 0`, if `p` and `w` are orthogonal of norm `R`, the curve `greatCircleCurve p w a` has
constant speed `|a| R`. -/
theorem greatCircleCurve_speed (hR : 0 < R)
    {p w : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = R) (hw : ‖w‖ = R)
    (horth : inner ℝ p w = 0) (a t : ℝ) :
    ‖deriv (fun s => greatCircleCurve p w a s) t‖ = |a| * R := by
  have hsq : ‖deriv (fun s => greatCircleCurve p w a s) t‖ ^ 2 =
      (|a| * R) ^ 2 := by
    rw [deriv_greatCircleCurve, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hp, hw,
      horth]
    rw [show inner ℝ w p = 0 from by rw [real_inner_comm]; exact horth]
    have htrig : Real.cos (a * t) ^ 2 + Real.sin (a * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (a * t)
    have habs : (|a| * R) ^ 2 = a ^ 2 * R ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [habs]
    nlinarith [htrig]
  have hnorm : ‖deriv (fun s => greatCircleCurve p w a s) t‖ =
      Real.sqrt ((|a| * R) ^ 2) := by
    rw [← hsq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hnorm, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hR, abs_abs]

/-- For `a ≠ 0`, the curve `greatCircleCurve p w a` is periodic with period `2 π / a`. -/
theorem greatCircleCurve_periodic
    (p w : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : a ≠ 0) :
    Function.Periodic (fun t => greatCircleCurve p w a t)
      (2 * Real.pi / a) := by
  intro t
  have harg : a * (t + 2 * Real.pi / a) = a * t + 2 * Real.pi := by
    field_simp
  simp only [greatCircleCurve, harg, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- For `R > 0`, if `p` and `w` are orthogonal of norm `R`, the curve `greatCircleCurve p w a` stays
in the great circle cut out by the plane they span. -/
theorem greatCircleCurve_mem_greatCircleSet
    (hR : 0 < R) {p w : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = R)
    (hw : ‖w‖ = R) (horth : inner ℝ p w = 0) (a t : ℝ) :
    greatCircleCurve p w a t ∈
      greatCircleSet R (Submodule.span ℝ {p, w}) := by
  refine ⟨greatCircleCurve_mem_sphere hR hp hw horth a t,
    ?_⟩
  have hpS : p ∈ Submodule.span ℝ ({p, w} : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Submodule.subset_span (by simp)
  have hwS : w ∈ Submodule.span ℝ ({p, w} : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Submodule.subset_span (by simp)
  exact (Submodule.span ℝ {p, w}).add_mem
    ((Submodule.span ℝ {p, w}).smul_mem _ hpS)
    ((Submodule.span ℝ {p, w}).smul_mem _ hwS)

/-- The acceleration of `greatCircleCurve p w a` is a multiple of its position, so the curve has
radial acceleration. -/
theorem hasRadialAcceleration_greatCircleCurve (p w : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    HasRadialAcceleration (fun t => greatCircleCurve p w a t) := by
  intro t
  rw [deriv_deriv_greatCircleCurve]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Great circles through a point with a given velocity.** Let `p` be on the sphere of radius
`R > 0` about the origin and let `v ≠ 0` be tangent there. With `a = ‖v‖ / R` and
`v̂ = (R / ‖v‖) • v`, the curve `γ = greatCircleCurve p v̂ a` satisfies `γ 0 = p` and
`γ' 0 = v`, stays on the sphere, has radial acceleration, has constant speed `‖v‖`, is periodic
with period `2 π / a`, and stays in the great circle cut out by the plane spanned by `p` and
`v̂`. -/
theorem greatCircleCurve_spec (hR : 0 < R)
    {p v : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R)
    (hv : v ∈ tangentSubspace p) (hvn : v ≠ 0) {a : ℝ} (ha : a = ‖v‖ / R)
    {vhat : EuclideanSpace ℝ (Fin (n + 1))} (hvhat : vhat = (R / ‖v‖) • v) :
    (fun t => greatCircleCurve p vhat a t) 0 = p ∧
    deriv (fun t => greatCircleCurve p vhat a t) 0 = v ∧
    (∀ t, greatCircleCurve p vhat a t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ∧
    HasRadialAcceleration (fun t => greatCircleCurve p vhat a t) ∧
    (∀ t, ‖deriv (fun s => greatCircleCurve p vhat a s) t‖ = ‖v‖) ∧
    Function.Periodic (fun t => greatCircleCurve p vhat a t)
      (2 * Real.pi / a) ∧
    (∀ t, greatCircleCurve p vhat a t ∈
      greatCircleSet R (Submodule.span ℝ {p, vhat})) := by
  subst ha hvhat
  set a : ℝ := ‖v‖ / R with ha
  set vhat : EuclideanSpace ℝ (Fin (n + 1)) := (R / ‖v‖) • v with hvhat
  have hp_norm : ‖p‖ = R := (mem_sphere_norm p).mp hp
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hvn
  have hv_inner : inner ℝ p v = 0 :=
    (mem_tangentSubspace p v).mp hv
  have hvhat_norm : ‖vhat‖ = R := by
    change ‖(R / ‖v‖) • v‖ = R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hv_norm_pos)]
    field_simp
  have hvhat_inner : inner ℝ p vhat = 0 := by
    change inner ℝ p ((R / ‖v‖) • v) = 0
    rw [inner_smul_right, hv_inner, mul_zero]
  have ha_pos : 0 < a := div_pos hv_norm_pos hR
  refine ⟨greatCircleCurve_zero p vhat a, ?_, fun t =>
    greatCircleCurve_mem_sphere hR hp_norm hvhat_norm
      hvhat_inner a t,
    hasRadialAcceleration_greatCircleCurve p vhat a, fun t => ?_,
    greatCircleCurve_periodic p vhat (ne_of_gt ha_pos), fun t =>
    greatCircleCurve_mem_greatCircleSet hR hp_norm hvhat_norm
      hvhat_inner a t⟩
  · rw [deriv_greatCircleCurve_zero]
    show a • vhat = v
    change (‖v‖ / R) • ((R / ‖v‖) • v) = v
    rw [smul_smul]
    have hcoef : ‖v‖ / R * (R / ‖v‖) = 1 := by field_simp
    rw [hcoef, one_smul]
  · rw [greatCircleCurve_speed hR hp_norm hvhat_norm hvhat_inner a t,
      abs_of_pos ha_pos]
    change ‖v‖ / R * R = ‖v‖
    field_simp

/-- **Curves with radial acceleration on a sphere parametrise great circles.** Let `γ` be a
`C²` curve on the sphere of radius `R > 0` about the origin whose acceleration is always a
multiple of its position, with `γ' 0 ≠ 0`. Then `γ = greatCircleCurve (γ 0) w a` for
`a = ‖γ' 0‖ / R > 0` and `w = (R / ‖γ' 0‖) • γ' 0`, which has norm `R` and is orthogonal to
`γ 0`. With `MathlibExt.Geometry.SphereGreatCircles.greatCircleCurve_spec` this says that such
curves are exactly the curves `greatCircleCurve p w a` with `a ≠ 0` and `p`, `w` orthogonal of
norm `R`. -/
theorem eq_greatCircleCurve (hR : 0 < R)
    (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))) (hγ : ContDiff ℝ 2 γ)
    (hγmem : ∀ t, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R)
    (hgeo : HasRadialAcceleration γ)
    (hv0 : deriv γ 0 ≠ 0) :
    ∃ a w, a = ‖deriv γ 0‖ / R ∧ w = (R / ‖deriv γ 0‖) • deriv γ 0 ∧ 0 < a ∧ ‖w‖ = R ∧
      inner ℝ (γ 0) w = 0 ∧ ∀ t, γ t = greatCircleCurve (γ 0) w a t := by
  have hγdiff : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hγ'diff : Differentiable ℝ (fun s => deriv γ s) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hγ).2.2.differentiable one_ne_zero
  have hnorm : ∀ t, ‖γ t‖ = R :=
    fun t => (mem_sphere_norm (γ t)).mp (hγmem t)
  have htan : ∀ t, deriv γ t ∈ tangentSubspace (γ t) := by
    intro t
    rw [mem_tangentSubspace]
    have hconst : (fun s => inner ℝ (γ s) (γ s)) = fun _ => R ^ 2 :=
      funext fun s => by rw [real_inner_self_eq_norm_sq, hnorm s]
    have hd : deriv (fun s => inner ℝ (γ s) (γ s)) t = 0 := by
      rw [hconst]
      exact deriv_const t _
    have hd2 := deriv_inner_apply ℝ (hγdiff t) (hγdiff t)
    rw [hd, real_inner_comm (deriv γ t) (γ t)] at hd2
    rw [show inner ℝ (γ t) (deriv γ t) = inner ℝ (deriv γ t) (γ t) from
      real_inner_comm _ _]
    linarith
  have hacc_mem : ∀ t, deriv (fun s => deriv γ s) t ∈ (tangentSubspace (γ t))ᗮ :=
    fun t => Submodule.le_orthogonal_orthogonal _ (hgeo t)
  have hspeed : ∀ t, inner ℝ (deriv γ t) (deriv γ t) =
      inner ℝ (deriv γ 0) (deriv γ 0) := by
    have hzero : ∀ s, deriv (fun u => inner ℝ (deriv γ u) (deriv γ u)) s = 0 := by
      intro s
      rw [deriv_inner_apply ℝ (hγ'diff s) (hγ'diff s)]
      have h1 : inner ℝ (deriv γ s) (deriv (fun u => deriv γ u) s) = 0 :=
        (Submodule.mem_orthogonal _ _).mp (hacc_mem s) _ (htan s)
      have h2 : inner ℝ (deriv (fun u => deriv γ u) s) (deriv γ s) = 0 := by
        rw [real_inner_comm]
        exact h1
      rw [h1, h2, add_zero]
    intro t
    exact is_const_of_deriv_eq_zero (hγ'diff.inner ℝ hγ'diff) hzero t 0
  have hacc_eq : ∀ t, deriv (fun s => deriv γ s) t =
      (-(inner ℝ (deriv γ 0) (deriv γ 0) / R ^ 2)) • γ t := by
    intro t
    have hγnorm : inner ℝ (γ t) (γ t) = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hnorm t]
    have hinnerγz : inner ℝ (γ t) (deriv (fun s => deriv γ s) t) =
        -inner ℝ (deriv γ 0) (deriv γ 0) := by
      have hfun0 : (fun s => inner ℝ (γ s) (deriv γ s)) = fun _ => (0 : ℝ) :=
        funext fun s =>
          (mem_tangentSubspace (γ s) (deriv γ s)).mp (htan s)
      have hd : deriv (fun s => inner ℝ (γ s) (deriv γ s)) t = 0 := by
        rw [hfun0]
        exact deriv_const t _
      have hd2 := deriv_inner_apply ℝ (hγdiff t) (hγ'diff t)
      rw [hd, hspeed t] at hd2
      linarith
    have hR2ne : (R ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hR.ne'
    have hmemS : deriv (fun s => deriv γ s) t -
          (-(inner ℝ (deriv γ 0) (deriv γ 0) / R ^ 2)) • γ t ∈
        tangentSubspace (γ t) := by
      rw [mem_tangentSubspace, inner_sub_right, inner_smul_right,
        hinnerγz, hγnorm]
      rw [show (-(inner ℝ (deriv γ 0) (deriv γ 0) / R ^ 2)) * R ^ 2 =
          -inner ℝ (deriv γ 0) (deriv γ 0) by
        rw [neg_mul, div_mul_cancel₀ _ hR2ne]]
      ring
    have hγO : γ t ∈ (tangentSubspace (γ t))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [real_inner_comm]
      exact (mem_tangentSubspace (γ t) u).mp hu
    have hmemO : deriv (fun s => deriv γ s) t -
          (-(inner ℝ (deriv γ 0) (deriv γ 0) / R ^ 2)) • γ t ∈
        (tangentSubspace (γ t))ᗮ :=
      (tangentSubspace (γ t))ᗮ.sub_mem (hacc_mem t)
        ((tangentSubspace (γ t))ᗮ.smul_mem _ hγO)
    have hinner0 : inner ℝ (deriv (fun s => deriv γ s) t -
          (-(inner ℝ (deriv γ 0) (deriv γ 0) / R ^ 2)) • γ t)
        (deriv (fun s => deriv γ s) t -
          (-(inner ℝ (deriv γ 0) (deriv γ 0) / R ^ 2)) • γ t) = 0 :=
      (Submodule.mem_orthogonal _ _).mp hmemO _ hmemS
    have hzero := inner_self_eq_zero.mp hinner0
    exact sub_eq_zero.mp hzero
  have hv0_norm : 0 < ‖deriv γ 0‖ := norm_pos_iff.mpr hv0
  have hw_norm : ‖(R / ‖deriv γ 0‖) • deriv γ 0‖ = R := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR hv0_norm)]
    field_simp
  have hw_inner : inner ℝ (γ 0) ((R / ‖deriv γ 0‖) • deriv γ 0) = 0 := by
    rw [inner_smul_right]
    have h : inner ℝ (γ 0) (deriv γ 0) = 0 :=
      (mem_tangentSubspace (γ 0) (deriv γ 0)).mp (htan 0)
    rw [h, mul_zero]
  refine ⟨‖deriv γ 0‖ / R, (R / ‖deriv γ 0‖) • deriv γ 0, rfl, rfl,
    div_pos hv0_norm hR, hw_norm, hw_inner, ?_⟩
  intro t
  set η : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    greatCircleCurve (γ 0) ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) with hη
  have ha2 : (‖deriv γ 0‖ / R) ^ 2 =
      inner ℝ (deriv γ 0) (deriv γ 0) / R ^ 2 := by
    rw [div_pow, real_inner_self_eq_norm_sq]
  have hηcont : ContDiff ℝ ∞
      (fun s => η s) :=
    contDiff_greatCircleCurve _ _ _
  have hηdiff : Differentiable ℝ
      (fun s => η s) :=
    (contDiff_infty_iff_deriv.mp hηcont).1
  have hη'diff : Differentiable ℝ
      (fun s => deriv (fun u => η u) s) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hηcont).2).1
  have hFdiff : Differentiable ℝ
      (fun u => deriv γ u - deriv (fun s => η s) u) :=
    hγ'diff.sub hη'diff
  have hGdiff : Differentiable ℝ
      (fun u => γ u - η u) :=
    hγdiff.sub hηdiff
  have hEdiff : Differentiable ℝ
      (fun u => inner ℝ (deriv γ u - deriv (fun s => greatCircleCurve
          (γ 0) ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) s) u)
        (deriv γ u - deriv (fun s => η s) u) +
        (‖deriv γ 0‖ / R) ^ 2 * inner ℝ (γ u - η u)
          (γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u)) :=
    (hFdiff.inner ℝ hFdiff).add ((hGdiff.inner ℝ hGdiff).const_mul _)
  have hEderiv : ∀ s, deriv
      (fun u => inner ℝ (deriv γ u - deriv (fun v => greatCircleCurve
          (γ 0) ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u)
        (deriv γ u - deriv (fun v => η v) u) +
        (‖deriv γ 0‖ / R) ^ 2 * inner ℝ (γ u - η u)
          (γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u)) s = 0 := by
    intro s
    have hderivF : deriv
        (fun u => deriv γ u - deriv (fun v => η v) u) s =
        (-((‖deriv γ 0‖ / R) ^ 2)) •
          (γ s - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) s) := by
      have hsub : deriv ((fun u => deriv γ u) -
            (fun u => deriv (fun v => greatCircleCurve (γ 0)
              ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u)) s =
          deriv (fun u => deriv γ u) s -
            deriv (fun u => deriv (fun v => greatCircleCurve (γ 0)
              ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u) s :=
        deriv_sub (hγ'diff s) (hη'diff s)
      rw [hacc_eq s, deriv_deriv_greatCircleCurve, ← ha2] at hsub
      rw [smul_sub]
      exact hsub
    have hderivG : deriv
        (fun u => γ u - η u) s =
        deriv γ s - deriv (fun v => η v) s :=
      deriv_sub (hγdiff s) (hηdiff s)
    have e1 : deriv (fun u => inner ℝ (deriv γ u - deriv
          (fun v => greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u)
          (deriv γ u - deriv (fun v => greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u)) s =
        inner ℝ (deriv γ s - deriv (fun v => greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) s)
          (deriv (fun u => deriv γ u - deriv (fun v => greatCircleCurve
            (γ 0) ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u) s) +
        inner ℝ (deriv (fun u => deriv γ u - deriv
            (fun v => greatCircleCurve (γ 0)
              ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u) s)
          (deriv γ s - deriv (fun v => greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) s) :=
      deriv_inner_apply ℝ (hFdiff s) (hFdiff s)
    have e2 : deriv (fun u => (‖deriv γ 0‖ / R) ^ 2 * inner ℝ
          (γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u)
          (γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u)) s =
        (‖deriv γ 0‖ / R) ^ 2 * (inner ℝ (γ s - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) s)
          (deriv (fun u => γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u) s) +
        inner ℝ (deriv (fun u => γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u) s)
          (γ s - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) s)) := by
      rw [deriv_const_mul _ ((hGdiff.inner ℝ hGdiff) s),
        deriv_inner_apply ℝ (hGdiff s) (hGdiff s)]
    have e0 : deriv (fun u => inner ℝ (deriv γ u - deriv
          (fun v => greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u)
          (deriv γ u - deriv (fun v => greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u) +
        (‖deriv γ 0‖ / R) ^ 2 * inner ℝ (γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u)
          (γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u)) s =
        deriv (fun u => inner ℝ (deriv γ u - deriv
          (fun v => greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u)
          (deriv γ u - deriv (fun v => greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) u)) s +
        deriv (fun u => (‖deriv γ 0‖ / R) ^ 2 * inner ℝ
          (γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u)
          (γ u - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) u)) s :=
      deriv_add ((hFdiff.inner ℝ hFdiff) s)
        (((hGdiff.inner ℝ hGdiff).const_mul _) s)
    rw [e0, e1, e2, hderivF, hderivG]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_sub_left, inner_sub_right]
    ring
  have hEconst := is_const_of_deriv_eq_zero hEdiff hEderiv t 0
  have hE0 : inner ℝ (deriv γ 0 - deriv (fun v => greatCircleCurve
        (γ 0) ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) v) 0)
      (deriv γ 0 - deriv (fun v => η v) 0) +
      (‖deriv γ 0‖ / R) ^ 2 * inner ℝ (γ 0 - η 0)
        (γ 0 - η 0) = 0 := by
    have hη0 : η 0 = γ 0 :=
      greatCircleCurve_zero _ _ _
    have hηderiv0 : deriv (fun v => η v) 0 = deriv γ 0 := by
      rw [deriv_greatCircleCurve_zero, smul_smul]
      have hcoef : (‖deriv γ 0‖ / R) * (R / ‖deriv γ 0‖) = 1 := by
        field_simp
      rw [hcoef, one_smul]
    rw [hη0, hηderiv0, sub_self, sub_self]
    simp
  rw [hE0] at hEconst
  have hGG_nonneg : 0 ≤ inner ℝ (γ t - greatCircleCurve (γ 0)
      ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) t)
      (γ t - η t) :=
    real_inner_self_nonneg
  have hFF_nonneg : 0 ≤ inner ℝ (deriv γ t - deriv
      (fun v => η v) t)
      (deriv γ t - deriv (fun v => η v) t) :=
    real_inner_self_nonneg
  have ha2pos : (0 : ℝ) < (‖deriv γ 0‖ / R) ^ 2 := sq_pos_of_pos
    (div_pos hv0_norm hR)
  have hGG0 : inner ℝ (γ t - greatCircleCurve (γ 0)
      ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) t)
      (γ t - η t) = 0 := by
    have hterm_nonneg : 0 ≤ (‖deriv γ 0‖ / R) ^ 2 *
        inner ℝ (γ t - η t)
          (γ t - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) t) :=
      mul_nonneg ha2pos.le hGG_nonneg
    have hterm0 : (‖deriv γ 0‖ / R) ^ 2 *
        inner ℝ (γ t - η t)
          (γ t - greatCircleCurve (γ 0)
            ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) t) = 0 := by
      linarith [hEconst, hFF_nonneg, hterm_nonneg]
    exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt ha2pos)
  have hG0 : γ t - greatCircleCurve (γ 0)
      ((R / ‖deriv γ 0‖) • deriv γ 0) (‖deriv γ 0‖ / R) t = 0 :=
    inner_self_eq_zero.mp hGG0
  exact sub_eq_zero.mp hG0

/-- For `R > 0`, if `p` and `w` are orthogonal of norm `R` and `a ≠ 0`, the image of
`greatCircleCurve p w a` is exactly the great circle cut out by the plane spanned by `p` and `w`. -/
theorem range_greatCircleCurve (hR : 0 < R)
    {p w : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ = R) (hw : ‖w‖ = R)
    (horth : inner ℝ p w = 0) {a : ℝ} (ha : a ≠ 0) :
    Set.range (fun t => greatCircleCurve p w a t) =
      greatCircleSet R (Submodule.span ℝ {p, w}) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact greatCircleCurve_mem_greatCircleSet hR hp hw horth a t
  · intro hx
    obtain ⟨hx_sphere, hx_span⟩ := hx
    have hx_span' : x ∈ Submodule.span ℝ ({p, w} : Set
        (EuclideanSpace ℝ (Fin (n + 1)))) := hx_span
    rw [Submodule.mem_span_pair] at hx_span'
    obtain ⟨α, β, hx_eq⟩ := hx_span'
    have hx_norm : ‖x‖ = R := (mem_sphere_norm x).mp hx_sphere
    have hαβ : α ^ 2 + β ^ 2 = 1 := by
      have h1 : inner ℝ x x = R ^ 2 := by
        rw [real_inner_self_eq_norm_sq, hx_norm]
      rw [← hx_eq] at h1
      simp only [inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hp, hw, horth] at h1
      rw [show inner ℝ w p = 0 from by rw [real_inner_comm]; exact horth] at h1
      have hR2ne : (R ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hR.ne'
      have h2 : (α ^ 2 + β ^ 2) * R ^ 2 = 1 * R ^ 2 := by
        rw [one_mul]
        linear_combination h1
      exact mul_right_cancel₀ hR2ne h2
    have hα_abs : |α| ≤ 1 := by
      apply abs_le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 1)
      nlinarith [hαβ, sq_nonneg β]
    have hα1 : -1 ≤ α := neg_le_of_abs_le hα_abs
    have hα2 : α ≤ 1 := le_of_abs_le hα_abs
    rcases le_total 0 β with hβ | hβ
    · refine ⟨Real.arccos α / a, ?_⟩
      have harg : a * (Real.arccos α / a) = Real.arccos α := by
        field_simp
      change Real.cos (a * (Real.arccos α / a)) • p +
          Real.sin (a * (Real.arccos α / a)) • w = x
      rw [harg, Real.cos_arccos hα1 hα2]
      have hsin : Real.sin (Real.arccos α) = β := by
        rw [Real.sin_arccos α]
        have hsq : (1 : ℝ) - α ^ 2 = β ^ 2 := by linarith [hαβ]
        rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hβ]
      rw [hsin]
      exact hx_eq
    · refine ⟨-Real.arccos α / a, ?_⟩
      have harg : a * (-Real.arccos α / a) = -Real.arccos α := by
        field_simp
      change Real.cos (a * (-Real.arccos α / a)) • p +
          Real.sin (a * (-Real.arccos α / a)) • w = x
      rw [harg, Real.cos_neg, Real.cos_arccos hα1 hα2]
      have hsin : Real.sin (-Real.arccos α) = β := by
        rw [Real.sin_neg, Real.sin_arccos α]
        have hsq : (1 : ℝ) - α ^ 2 = β ^ 2 := by linarith [hαβ]
        rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos hβ]
        linarith
      rw [hsin]
      exact hx_eq

private theorem exists_pair_norm_eq_inner_eq_zero_span_eq
    (hR : 0 < R) (Plane : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hPlane : Module.finrank ℝ Plane = 2) :
    ∃ p w, p ∈ Plane ∧ w ∈ Plane ∧ ‖p‖ = R ∧ ‖w‖ = R ∧
      inner ℝ p w = 0 ∧ Submodule.span ℝ {p, w} = Plane := by
  classical
  let b0 := stdOrthonormalBasis ℝ Plane
  have hcard : Fintype.card (Fin (Module.finrank ℝ Plane)) = 2 := by
    rw [Fintype.card_fin]
    exact hPlane
  let e : Fin (Module.finrank ℝ Plane) ≃ Fin 2 :=
    Fintype.equivFinOfCardEq hcard
  let b := b0.reindex e
  have hb_orth : Orthonormal ℝ b := b.orthonormal
  set u0 : EuclideanSpace ℝ (Fin (n + 1)) :=
    ((b 0 : Plane) : EuclideanSpace ℝ (Fin (n + 1))) with hu0
  set u1 : EuclideanSpace ℝ (Fin (n + 1)) :=
    ((b 1 : Plane) : EuclideanSpace ℝ (Fin (n + 1))) with hu1
  have hu0_norm : ‖u0‖ = 1 := by
    rw [hu0, Submodule.norm_coe]
    exact hb_orth.1 0
  have hu1_norm : ‖u1‖ = 1 := by
    rw [hu1, Submodule.norm_coe]
    exact hb_orth.1 1
  have hu01 : inner ℝ u0 u1 = 0 := by
    have h := hb_orth.2 (show (0 : Fin 2) ≠ 1 by decide)
    rw [hu0, hu1, ← Submodule.coe_inner]
    exact h
  refine ⟨R • u0, R • u1, Plane.smul_mem R (b 0).2,
    Plane.smul_mem R (b 1).2, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, hu0_norm, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  · rw [norm_smul, hu1_norm, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  · rw [inner_smul_left, inner_smul_right, hu01]
    simp
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Plane.smul_mem R (b 0).2
      · exact Plane.smul_mem R (b 1).2
    · intro x hx
      let y : Plane := ⟨x, hx⟩
      have hsum : ∑ i, (b.toBasis.repr y) i • b i = y :=
        b.toBasis.sum_repr y
      have hcoe : ((∑ i, (b.toBasis.repr y) i • b i : Plane) :
          EuclideanSpace ℝ (Fin (n + 1))) = x := by
        rw [hsum]
      rw [Fin.sum_univ_two] at hcoe
      simp only [Submodule.coe_add, Submodule.coe_smul] at hcoe
      rw [Submodule.mem_span_pair]
      refine ⟨(b.toBasis.repr y) 0 / R, (b.toBasis.repr y) 1 / R, ?_⟩
      have e0 : ((b.toBasis.repr y) 0 / R) • (R • u0) =
          (b.toBasis.repr y) 0 • u0 := by
        rw [smul_smul]
        congr 1
        field_simp
      have e1 : ((b.toBasis.repr y) 1 / R) • (R • u1) =
          (b.toBasis.repr y) 1 • u1 := by
        rw [smul_smul]
        congr 1
        field_simp
      rw [e0, e1]
      exact hcoe

/-- **Every great circle is traced by a great-circle curve.** For `R > 0` and a plane `P`, there are
orthogonal `p, w ∈ P` of norm `R` and a speed `a > 0` with `span ℝ {p, w} = P` and the image of
`greatCircleCurve p w a` equal to `greatCircleSet R P`. -/
theorem exists_greatCircleCurve_range_eq (hR : 0 < R)
    (Plane : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hPlane : Module.finrank ℝ Plane = 2) :
    ∃ p w a, 0 < a ∧ p ∈ Plane ∧ w ∈ Plane ∧ ‖p‖ = R ∧ ‖w‖ = R ∧
      inner ℝ p w = 0 ∧ Submodule.span ℝ {p, w} = Plane ∧
      Set.range (fun t => greatCircleCurve p w a t) =
        greatCircleSet R Plane := by
  obtain ⟨p, w, hp_mem, hw_mem, hp, hw, horth, hspan⟩ :=
    exists_pair_norm_eq_inner_eq_zero_span_eq hR Plane hPlane
  have ha_pos : (0 : ℝ) < 1 / R := by positivity
  refine ⟨p, w, 1 / R, ha_pos, hp_mem, hw_mem, hp, hw, horth, hspan, ?_⟩
  rw [range_greatCircleCurve hR hp hw horth
    (ne_of_gt ha_pos), hspan]

end MathlibExt.Geometry.SphereGreatCircles
