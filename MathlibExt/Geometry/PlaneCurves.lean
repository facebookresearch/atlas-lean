/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.HopfUmlaufsatz

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tangent angles and the congruence theorem for plane curves

We work with curves `γ : ℝ → ℝ²` in the Euclidean plane, using the conventions of
`MathlibExt.Geometry.HopfUmlaufsatz` (`Plane`, `velocity`, `det2`, `IsTangentAngleLift`,
`signedCurvature`). A curve is *regular* when its velocity never vanishes.

* A continuous tangent angle of `γ` is a continuous `θ : ℝ → ℝ` with
  `γ'(t) = ‖γ'(t)‖ (cos θ(t), sin θ(t))` (`PlaneCurve.IsContinuousTangentAngle`). A regular curve
  with continuous velocity has one, obtained by lifting the unit tangent through the covering map
  `ℝ → S¹` (`PlaneCurve.exists_isContinuousTangentAngle`), and two of them differ by a constant
  integer multiple of `2π` (`PlaneCurve.IsContinuousTangentAngle.exists_int_eq_add`).
* If the velocity of a regular curve is periodic with period `L`, then `θ(t + L) - θ(t)` is the
  same integer multiple of `2π` for every `t` and every continuous tangent angle `θ`: the rotation
  index is an integer (`PlaneCurve.exists_int_tangentAngle_add_sub`).
* For a unit-speed `C²` curve, every continuous tangent angle is continuously differentiable, with
  derivative the signed curvature `det(γ', γ'')`; in particular it is a tangent-angle lift in the
  sense of `IsTangentAngleLift`, and such lifts exist
  (`PlaneCurve.IsContinuousTangentAngle.hasDerivAt`,
  `PlaneCurve.IsContinuousTangentAngle.isTangentAngleLift`,
  `PlaneCurve.exists_isTangentAngleLift`, `PlaneCurve.signedCurvature_eq_det2`). Combined with
  `hopf_umlaufsatz`: if `r` is of class `C²`, `2π`-periodic, injective on `[0, 2π)`, of unit speed
  (so of length `2π` over a period) and of positive signed area `½∫₀^{2π} det(r, r') > 0`, then
  `∫₀^{2π} det(r', r'') = 2π` (`PlaneCurve.integral_det2_velocity_eq_two_pi`).
* Two unit-speed `C²` curves have the same signed curvature `det(γ', γ'')` at every parameter if
  and only if one is obtained from the other by a rotation followed by a translation
  (`PlaneCurve.det2_velocity_eq_iff_exists_rotation`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Theorem 1.5 (stated there for
  smooth curves on a compact interval `[a, b]`; here for `C²` curves on all of `ℝ`), Theorem 1.6
  (total curvature, for the integral corollary), and Chapter 9 (tangent angle functions and the
  rotation index; Problem 9-12).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology Complex
open scoped Real ComplexConjugate
open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz

namespace PlaneCurve

/-! ### Identification of the plane with `ℂ` -/

/-- The identification of the Euclidean plane with `ℂ`, `(x, y) ↦ x + y i`. -/
private noncomputable def toC : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem toC_apply (v : Plane) : toC v = (v 0 : ℂ) + (v 1 : ℂ) * I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v

private theorem toC_cos_sin (θ : ℝ) : toC !₂[Real.cos θ, Real.sin θ] = (Circle.exp θ : ℂ) := by
  rw [toC_apply, Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private theorem det2_eq (u v : Plane) : det2 u v = (conj (toC u) * toC v).im := by
  simp only [det2, toC_apply]
  simp
  ring

/-- The unit vector `w / ‖w‖` as an element of the circle (junk value `1` at `0`). This is a copy
of the private helper `toCircle` of `MathlibExt.Geometry.HopfUmlaufsatz`, which is not exported. -/
private noncomputable def toCircle (w : ℂ) : Circle :=
  if hw : w = 0 then 1 else
    ⟨w / (‖w‖ : ℂ), by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]⟩

private theorem coe_toCircle {w : ℂ} (hw : w ≠ 0) : (toCircle w : ℂ) = w / (‖w‖ : ℂ) := by
  simp [toCircle, hw]

private theorem continuousAt_toCircle {w : ℂ} (hw : w ≠ 0) : ContinuousAt toCircle w := by
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
  have h : ∀ᶠ v in 𝓝 w, v ≠ 0 := isOpen_ne.mem_nhds hw
  have hc : ContinuousAt (fun v : ℂ => v / (‖v‖ : ℂ)) w :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by exact_mod_cast norm_ne_zero_iff.2 hw)
  refine hc.congr ?_
  filter_upwards [h] with v hv
  exact (coe_toCircle hv).symm

/-- For a nonzero vector `v`, `v = ‖v‖ (cos θ, sin θ)` exactly when the unit vector of `v` is
`e^{iθ}`. -/
private theorem eq_norm_smul_iff {v : Plane} (hv : v ≠ 0) (θ : ℝ) :
    v = ‖v‖ • !₂[Real.cos θ, Real.sin θ] ↔ Circle.exp θ = toCircle (toC v) := by
  have hv' : toC v ≠ 0 := by simpa using hv
  have hn : ((‖toC v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv'
  rw [← toC.injective.eq_iff, map_smul, toC_cos_sin, ← Circle.coe_inj, coe_toCircle hv',
    ← toC.norm_map, Complex.real_smul, eq_div_iff hn, eq_comm, mul_comm]

/-! ### Continuous tangent angles -/

/-- A **continuous tangent angle** of a plane curve `γ : ℝ → ℝ²` is a continuous function
`θ : ℝ → ℝ` such that the velocity of `γ` is `γ'(t) = ‖γ'(t)‖ (cos θ(t), sin θ(t))` for every
`t ∈ ℝ`. Where the velocity does not vanish, `θ(t)` is an angle of the unit tangent vector; where
it vanishes, the condition places no constraint on `θ(t)`. -/
def IsContinuousTangentAngle (γ : ℝ → Plane) (θ : ℝ → ℝ) : Prop :=
  Continuous θ ∧ ∀ t, velocity γ t = ‖velocity γ t‖ • !₂[Real.cos (θ t), Real.sin (θ t)]

private theorem isContinuousTangentAngle_iff {γ : ℝ → Plane} (hreg : ∀ t, velocity γ t ≠ 0)
    {θ : ℝ → ℝ} : IsContinuousTangentAngle γ θ ↔
      Continuous θ ∧ Circle.exp ∘ θ = fun t => toCircle (toC (velocity γ t)) := by
  simp only [IsContinuousTangentAngle, funext_iff, Function.comp_apply,
    eq_norm_smul_iff (hreg _)]

/-- The unit tangent of a regular curve with continuous velocity, as a continuous map to the
circle. -/
private noncomputable def unitTangent {γ : ℝ → Plane} (hγ : Continuous (velocity γ))
    (hreg : ∀ t, velocity γ t ≠ 0) : C(ℝ, Circle) :=
  ⟨fun t => toCircle (toC (velocity γ t)), continuous_iff_continuousAt.2 fun t =>
    (continuousAt_toCircle (by simpa using hreg t)).comp
      (toC.continuous.comp hγ).continuousAt⟩

/-- Let `γ : ℝ → ℝ²` be a plane curve whose velocity is continuous and never vanishes. Then `γ`
has a continuous tangent angle: a continuous `θ : ℝ → ℝ` with
`γ'(t) = ‖γ'(t)‖ (cos θ(t), sin θ(t))` for all `t`. -/
theorem exists_isContinuousTangentAngle {γ : ℝ → Plane} (hγ : Continuous (velocity γ))
    (hreg : ∀ t, velocity γ t ≠ 0) : ∃ θ, IsContinuousTangentAngle γ θ := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (unitTangent hγ hreg 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (unitTangent hγ hreg) 0 θ₀ hθ₀
  exact ⟨F, (isContinuousTangentAngle_iff hreg).2 ⟨F.continuous, hF⟩⟩

/-- Let `γ : ℝ → ℝ²` be a plane curve whose velocity never vanishes. Any two continuous tangent
angles `θ₁`, `θ₂` of `γ` differ by a constant integer multiple of `2π`: there is `k : ℤ` with
`θ₂(t) = θ₁(t) + 2πk` for all `t`. -/
theorem IsContinuousTangentAngle.exists_int_eq_add {γ : ℝ → Plane}
    (hreg : ∀ t, velocity γ t ≠ 0) {θ₁ θ₂ : ℝ → ℝ} (h₁ : IsContinuousTangentAngle γ θ₁)
    (h₂ : IsContinuousTangentAngle γ θ₂) : ∃ k : ℤ, ∀ t, θ₂ t = θ₁ t + 2 * π * k := by
  rw [isContinuousTangentAngle_iff hreg] at h₁ h₂
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrFun (h₂.2.trans h₁.2.symm) 0)
  have hlift : Circle.exp ∘ θ₂ = Circle.exp ∘ fun t => θ₁ t + 2 * π * k := by
    rw [h₂.2, ← h₁.2]
    funext t
    simp [Circle.exp_add, Circle.exp_two_pi_mul_int]
  refine ⟨k, congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq h₂.1
    (h₁.1.add continuous_const) hlift 0 (by rw [hk]; ring))⟩

/-- Let `γ : ℝ → ℝ²` be a plane curve whose velocity never vanishes and is periodic with period
`L` (`γ'(t + L) = γ'(t)` for all `t`). Then there is an integer `k` such that every continuous
tangent angle `θ` of `γ` satisfies `θ(t + L) - θ(t) = 2πk` for every `t`. When `γ` has a continuous
tangent angle (for instance when its velocity is continuous,
`PlaneCurve.exists_isContinuousTangentAngle`), `k` is unique: it is the rotation index of `γ` over
a period. Otherwise the statement holds for every `k`. -/
theorem exists_int_tangentAngle_add_sub {γ : ℝ → Plane} (hreg : ∀ t, velocity γ t ≠ 0) {L : ℝ}
    (hper : ∀ t, velocity γ (t + L) = velocity γ t) :
    ∃ k : ℤ, ∀ θ, IsContinuousTangentAngle γ θ → ∀ t, θ (t + L) - θ t = 2 * π * k := by
  by_cases hex : ∃ θ, IsContinuousTangentAngle γ θ
  swap
  · exact ⟨0, fun θ hθ => absurd ⟨θ, hθ⟩ hex⟩
  obtain ⟨θ₀, hθ₀⟩ := hex
  have hshift : IsContinuousTangentAngle γ fun t => θ₀ (t + L) :=
    ⟨hθ₀.1.comp (continuous_id.add continuous_const), fun t => by
      rw [← hper t]; exact hθ₀.2 (t + L)⟩
  obtain ⟨k, hk⟩ := hθ₀.exists_int_eq_add hreg hshift
  refine ⟨k, fun θ hθ t => ?_⟩
  obtain ⟨m, hm⟩ := hθ₀.exists_int_eq_add hreg hθ
  rw [hm, hm, hk]
  ring

/-! ### Unit-speed curves of class `C²` -/

section UnitSpeed

variable {γ : ℝ → Plane}

private theorem hasDerivAt_velocity (hγ : ContDiff ℝ 2 γ) (t : ℝ) :
    HasDerivAt (velocity γ) (deriv (velocity γ) t) t :=
  ((hγ.differentiable_deriv_two) t).hasDerivAt

private theorem continuous_det2 (hγ : ContDiff ℝ 2 γ) :
    Continuous fun t => det2 (velocity γ t) (deriv (velocity γ) t) := by
  have h1 : Continuous (velocity γ) := hγ.continuous_deriv (by norm_num)
  have h2 : Continuous (deriv (velocity γ)) :=
    (hγ.deriv' (n := 1)).continuous_deriv le_rfl
  simp only [det2]
  fun_prop

/-- Let `γ : ℝ → ℝ²` be a unit-speed curve of class `C²`, and let `θ` be a continuous tangent angle
of `γ`. Then `θ` is differentiable, and its derivative at `t` is the signed curvature
`det(γ'(t), γ''(t))` of `γ`, where `det(u, v) = u₀ v₁ - u₁ v₀`. -/
theorem IsContinuousTangentAngle.hasDerivAt (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ t, ‖velocity γ t‖ = 1) {θ : ℝ → ℝ} (hθ : IsContinuousTangentAngle γ θ) (t : ℝ) :
    HasDerivAt θ (det2 (velocity γ t) (deriv (velocity γ) t)) t := by
  have hreg : ∀ t, velocity γ t ≠ 0 := fun t h => by simpa [h] using hunit t
  set ω : ℝ → ℝ := fun t => det2 (velocity γ t) (deriv (velocity γ) t) with hω
  set φ : ℝ → ℝ := fun t => θ 0 + ∫ s in (0 : ℝ)..t, ω s with hφ
  have hφd : ∀ t, HasDerivAt φ (ω t) t := fun t =>
    ((continuous_det2 hγ).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  -- the velocity in complex form and its derivative
  set w : ℝ → ℂ := fun t => toC (velocity γ t) with hw
  have hwd : ∀ t, HasDerivAt w (toC (deriv (velocity γ) t)) t := fun t =>
    (toC.toContinuousLinearEquiv.hasFDerivAt (x := velocity γ t)).comp_hasDerivAt t
      (hasDerivAt_velocity hγ t)
  have hwn : ∀ t, ‖w t‖ = 1 := fun t => by simp [w, hunit t]
  -- `w'' = i ω w` because `w` has unit length
  have hre : ∀ t, (conj (w t) * toC (deriv (velocity γ) t)).re = 0 := by
    intro t
    have h1 : HasDerivAt (fun t => ‖w t‖ ^ 2) (2 * inner ℝ (w t) (toC (deriv (velocity γ) t))) t :=
      (hwd t).norm_sq
    have h2 : HasDerivAt (fun t => ‖w t‖ ^ 2) 0 t := by
      simp only [hwn, one_pow]; exact hasDerivAt_const t 1
    have := h1.unique h2
    rw [Complex.inner, mul_comm] at this
    rw [mul_comm]
    linarith
  have hww : ∀ t, toC (deriv (velocity γ) t) = (ω t : ℂ) * I * w t := by
    intro t
    have hc : conj (w t) * toC (deriv (velocity γ) t) = (ω t : ℂ) * I := by
      apply Complex.ext <;> simp [hre t, hω, det2_eq, w]
    have hn : conj (w t) * w t = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hwn t]; simp
    calc toC (deriv (velocity γ) t) = (conj (w t) * w t) * toC (deriv (velocity γ) t) := by
          rw [hn, one_mul]
      _ = (ω t : ℂ) * I * w t := by rw [← hc]; ring
  -- `w · e^{-iφ}` is constant
  set k : ℝ → ℂ := fun t => w t * Complex.exp (-(φ t * I)) with hk
  have hkd : ∀ t, HasDerivAt k 0 t := by
    intro t
    have h3 : HasDerivAt (fun t => -((φ t : ℂ) * I)) (-((ω t : ℂ) * I)) t :=
      (((hφd t).ofReal_comp).mul_const I).neg
    convert (hwd t).mul h3.cexp using 1
    rw [hww t]; ring
  have hk0 : k 0 = 1 := by
    have h0 := (eq_norm_smul_iff (hreg 0) (θ 0)).1 (hθ.2 0)
    have hw0 : w 0 = Circle.exp (θ 0) := by
      rw [h0, coe_toCircle (by simpa using hreg 0)]
      simp [w, hunit 0]
    simp only [hk, hφ, intervalIntegral.integral_same, add_zero, hw0, Circle.coe_exp,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hkc : ∀ t, k t = 1 := fun t => by
    rw [← hk0]
    exact is_const_of_deriv_eq_zero (fun t => (hkd t).differentiableAt) (fun t => (hkd t).deriv) t 0
  -- hence `φ` is a continuous tangent angle agreeing with `θ` at `0`
  have hφθ : IsContinuousTangentAngle γ φ := by
    refine ⟨continuous_iff_continuousAt.2 fun t => (hφd t).continuousAt, fun t => ?_⟩
    rw [eq_norm_smul_iff (hreg t), ← Circle.coe_inj, coe_toCircle (by simpa using hreg t)]
    have h := hkc t
    simp only [hk] at h
    have : w t = Complex.exp (φ t * I) := by
      rw [← mul_one (Complex.exp _), ← h, mul_comm (w t), ← mul_assoc, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero, one_mul]
    rw [Circle.coe_exp, show toC (velocity γ t) = w t from rfl, this]
    simp [Complex.norm_exp_ofReal_mul_I]
  obtain ⟨m, hm⟩ := hθ.exists_int_eq_add hreg hφθ
  have hm0 : (m : ℝ) = 0 := by
    have := hm 0
    simp only [hφ, intervalIntegral.integral_same, add_zero] at this
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have : 2 * π * (m : ℝ) = 0 := by linarith
    simpa [hpi] using this
  have hθφ : θ = φ := funext fun t => by rw [hm t, hm0]; ring
  rw [hθφ]
  exact hφd t

/-- Let `γ : ℝ → ℝ²` be a unit-speed curve of class `C²`. Then every continuous tangent angle of
`γ` is a tangent-angle lift of `γ`: it is continuously differentiable and
`γ'(t) = (cos θ(t), sin θ(t))` for all `t`. -/
theorem IsContinuousTangentAngle.isTangentAngleLift (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ t, ‖velocity γ t‖ = 1) {θ : ℝ → ℝ} (hθ : IsContinuousTangentAngle γ θ) :
    IsTangentAngleLift γ θ where
  smooth := contDiff_one_iff_deriv.2 ⟨fun t => (hθ.hasDerivAt hγ hunit t).differentiableAt, by
    rw [show deriv θ = fun t => det2 (velocity γ t) (deriv (velocity γ) t) from
      funext fun t => (hθ.hasDerivAt hγ hunit t).deriv]
    exact continuous_det2 hγ⟩
  velocity_eq t := by
    have := hθ.2 t
    rwa [hunit t, one_smul] at this

/-- A unit-speed curve `γ : ℝ → ℝ²` of class `C²` has a tangent-angle lift: a continuously
differentiable `θ : ℝ → ℝ` with `γ'(t) = (cos θ(t), sin θ(t))` for all `t`. -/
theorem exists_isTangentAngleLift (hγ : ContDiff ℝ 2 γ) (hunit : ∀ t, ‖velocity γ t‖ = 1) :
    ∃ θ, IsTangentAngleLift γ θ := by
  have hreg : ∀ t, velocity γ t ≠ 0 := fun t h => by simpa [h] using hunit t
  obtain ⟨θ, hθ⟩ := exists_isContinuousTangentAngle (hγ.continuous_deriv (by norm_num)) hreg
  exact ⟨θ, hθ.isTangentAngleLift hγ hunit⟩

/-- Let `γ : ℝ → ℝ²` be a curve of class `C²` and `θ` a tangent-angle lift of `γ`, so that
`γ'(t) = (cos θ(t), sin θ(t))` and `γ` has unit speed. Then the signed curvature `θ'(t)` equals
`det(γ'(t), γ''(t))` for every `t`, where `det(u, v) = u₀ v₁ - u₁ v₀`. -/
theorem signedCurvature_eq_det2 (hγ : ContDiff ℝ 2 γ) {θ : ℝ → ℝ} (hθ : IsTangentAngleLift γ θ)
    (t : ℝ) : signedCurvature θ t = det2 (velocity γ t) (deriv (velocity γ) t) := by
  have hunit : ∀ t, ‖velocity γ t‖ = 1 := fun t => by
    rw [hθ.velocity_eq t, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  have hθ' : IsContinuousTangentAngle γ θ := ⟨hθ.smooth.continuous, fun t => by
    rw [hunit t, one_smul]; exact hθ.velocity_eq t⟩
  exact (hθ'.hasDerivAt hγ hunit t).deriv

/-- Turning tangents theorem in curvature form, for curves of length `2π`. Let `r : ℝ → ℝ²` be of
class `C²`, `2π`-periodic and injective on `[0, 2π)`, with `‖r'(t)‖ = 1` for all `t` (so its length
over a period is `2π`) and positive signed area `½∫₀^{2π} det(r(t), r'(t)) dt > 0`, where
`det(u, v) = u₀ v₁ - u₁ v₀` (these are the hypotheses `IsPositiveSimpleClosedUnitSpeedCurve` of
`hopf_umlaufsatz`, together with `C²` regularity). Then its signed curvature integrates to `2π`
over one period: `∫₀^{2π} det(r'(t), r''(t)) dt = 2π`. -/
theorem integral_det2_velocity_eq_two_pi {r : ℝ → Plane}
    (hr : IsPositiveSimpleClosedUnitSpeedCurve r) (h2 : ContDiff ℝ 2 r) :
    ∫ t in (0 : ℝ)..period, det2 (velocity r t) (deriv (velocity r) t) = 2 * π := by
  obtain ⟨α, hα⟩ := exists_isTangentAngleLift h2 hr.unit_speed
  rw [← hopf_umlaufsatz hr hα, totalCurvature]
  exact intervalIntegral.integral_congr fun t _ =>
    (signedCurvature_eq_det2 h2 hα t).symm

end UnitSpeed

/-! ### Congruence of unit-speed curves -/

section Congruence

variable {γ γ₁ γ₂ : ℝ → Plane}

private theorem det2_eq_basis_det (u v : Plane) :
    det2 u v = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![u, v] := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [det2, Module.Basis.toMatrix_apply]
  ring

private theorem det2_map (R : Plane →ₗ[ℝ] Plane) (u v : Plane) :
    det2 (R u) (R v) = LinearMap.det R * det2 u v := by
  rw [det2_eq_basis_det, det2_eq_basis_det, ← Module.Basis.det_comp]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

private theorem hasDerivAt_rigid (R : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) {f : ℝ → Plane} {v : Plane}
    {t : ℝ} (hf : HasDerivAt f v t) : HasDerivAt (fun t => R (f t) + p) (R v) t :=
  ((R.toContinuousLinearEquiv.hasFDerivAt (x := f t)).comp_hasDerivAt t hf).add_const p

/-- Let `γ : ℝ → ℝ²` be a curve of class `C²`, let `R` be a linear isometry of the plane with
determinant `1` (a rotation) and `p ∈ ℝ²`. Then the curve `t ↦ R(γ(t)) + p` has the same value of
`det(γ'(t), γ''(t))` as `γ` at every `t`, where `det(u, v) = u₀ v₁ - u₁ v₀`. -/
theorem det2_velocity_rotation_add (hγ : ContDiff ℝ 2 γ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : LinearMap.det (R : Plane →ₗ[ℝ] Plane) = 1) (p : Plane) (t : ℝ) :
    det2 (velocity (fun s => R (γ s) + p) t) (deriv (velocity fun s => R (γ s) + p) t) =
      det2 (velocity γ t) (deriv (velocity γ) t) := by
  have hv : velocity (fun s => R (γ s) + p) = fun s => R (velocity γ s) := funext fun s =>
    (hasDerivAt_rigid R p ((hγ.differentiable (by norm_num)) s).hasDerivAt).deriv
  have ha : deriv (velocity fun s => R (γ s) + p) t = R (deriv (velocity γ) t) := by
    rw [hv]
    have := hasDerivAt_rigid R 0 (hasDerivAt_velocity hγ t)
    simpa using this.deriv
  rw [ha, hv]
  change det2 ((R : Plane →ₗ[ℝ] Plane) _) ((R : Plane →ₗ[ℝ] Plane) _) = _
  rw [det2_map, hR, one_mul]

/-- Congruence theorem for plane curves. Let `γ₁, γ₂ : ℝ → ℝ²` be unit-speed curves of class `C²`.
Then `γ₁` and `γ₂` have the same signed curvature at every parameter,
`det(γ₁'(t), γ₁''(t)) = det(γ₂'(t), γ₂''(t))` for all `t` (where `det(u, v) = u₀ v₁ - u₁ v₀`), if
and only if `γ₂` is obtained from `γ₁` by a rotation followed by a translation: there are a linear
isometry `R` of the plane with determinant `1` and `p ∈ ℝ²` such that `γ₂(t) = R(γ₁(t)) + p` for
all `t`. -/
theorem det2_velocity_eq_iff_exists_rotation (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (h₁ : ∀ t, ‖velocity γ₁ t‖ = 1) (h₂ : ∀ t, ‖velocity γ₂ t‖ = 1) :
    (∀ t, det2 (velocity γ₁ t) (deriv (velocity γ₁) t) =
        det2 (velocity γ₂ t) (deriv (velocity γ₂) t)) ↔
      ∃ R : Plane ≃ₗᵢ[ℝ] Plane, LinearMap.det (R : Plane →ₗ[ℝ] Plane) = 1 ∧
        ∃ p : Plane, ∀ t, γ₂ t = R (γ₁ t) + p := by
  refine ⟨fun hκ => ?_, fun ⟨R, hR, p, hp⟩ t => ?_⟩
  swap
  · have : γ₂ = fun s => R (γ₁ s) + p := funext hp
    rw [this, det2_velocity_rotation_add hγ₁ R hR p t]
  -- tangent angles with the same derivative differ by a constant
  obtain ⟨θ₁, hθ₁⟩ := exists_isTangentAngleLift hγ₁ h₁
  obtain ⟨θ₂, hθ₂⟩ := exists_isTangentAngleLift hγ₂ h₂
  have hc₁ : IsContinuousTangentAngle γ₁ θ₁ := ⟨hθ₁.smooth.continuous, fun t => by
    rw [h₁ t, one_smul]; exact hθ₁.velocity_eq t⟩
  have hc₂ : IsContinuousTangentAngle γ₂ θ₂ := ⟨hθ₂.smooth.continuous, fun t => by
    rw [h₂ t, one_smul]; exact hθ₂.velocity_eq t⟩
  set c := θ₂ 0 - θ₁ 0
  have hθ : ∀ t, θ₂ t = θ₁ t + c := by
    have hd : ∀ t, HasDerivAt (fun t => θ₂ t - θ₁ t) 0 t := fun t => by
      have := (hc₂.hasDerivAt hγ₂ h₂ t).sub (hc₁.hasDerivAt hγ₁ h₁ t)
      rwa [hκ t, sub_self] at this
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
    simp only [c] at this ⊢
    linarith
  -- the rotation by `c`
  set R : Plane ≃ₗᵢ[ℝ] Plane := toC.trans ((rotation (Circle.exp c)).trans toC.symm) with hRdef
  have hRC : ∀ v, toC (R v) = Circle.exp c * toC v := fun v => by
    simp [hRdef, rotation_apply]
  have hRdet : LinearMap.det (R : Plane →ₗ[ℝ] Plane) = 1 := by
    have h := LinearMap.det_conj ((rotation (Circle.exp c)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
      toC.symm.toLinearEquiv
    rw [det_rotation] at h
    rw [← h]
    rfl
  -- the velocities correspond under `R`
  have hvel : ∀ t, velocity γ₂ t = R (velocity γ₁ t) := fun t => by
    apply toC.injective
    rw [hRC, hθ₂.velocity_eq t, hθ₁.velocity_eq t, toC_cos_sin, toC_cos_sin, hθ t,
      Circle.exp_add, Circle.coe_mul, mul_comm]
  -- so `γ₂ - R ∘ γ₁` is constant
  refine ⟨R, hRdet, γ₂ 0 - R (γ₁ 0), fun t => ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => γ₂ t - R (γ₁ t)) 0 t := fun t => by
    have h2 := ((hγ₂.differentiable (by norm_num)) t).hasDerivAt
    have h1 := hasDerivAt_rigid R 0 ((hγ₁.differentiable (by norm_num)) t).hasDerivAt
    simp only [add_zero] at h1
    have := h2.sub h1
    rwa [← velocity, ← velocity, hvel t, sub_self] at this
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  rw [← this]
  abel

end Congruence

end PlaneCurve
