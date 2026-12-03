/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import MathlibExt.Geometry.PlaneCurves

@[expose] public section

open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz

namespace MathlibExtTest.Geometry.PlaneCurves

/-! ### General statements -/

-- A regular curve with continuous velocity has a continuous tangent angle, unique up to `2πℤ`.
example {γ : ℝ → Plane} (hγ : Continuous (velocity γ)) (hreg : ∀ t, velocity γ t ≠ 0) :
    ∃ θ, PlaneCurve.IsContinuousTangentAngle γ θ :=
  PlaneCurve.exists_isContinuousTangentAngle hγ hreg

example {γ : ℝ → Plane} (hreg : ∀ t, velocity γ t ≠ 0) {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : PlaneCurve.IsContinuousTangentAngle γ θ₁)
    (h₂ : PlaneCurve.IsContinuousTangentAngle γ θ₂) :
    ∃ k : ℤ, ∀ t, θ₂ t = θ₁ t + 2 * Real.pi * k :=
  h₁.exists_int_eq_add hreg h₂

-- If the velocity of a regular curve is periodic, all its continuous tangent angles gain the same
-- integer multiple of `2π` over a period.
example {γ : ℝ → Plane} (hreg : ∀ t, velocity γ t ≠ 0)
    (hper : ∀ t, velocity γ (t + period) = velocity γ t) :
    ∃ k : ℤ, ∀ θ, PlaneCurve.IsContinuousTangentAngle γ θ → ∀ t,
      θ (t + period) - θ t = 2 * Real.pi * k :=
  PlaneCurve.exists_int_tangentAngle_add_sub hreg hper

-- Every positively oriented simple closed unit-speed `C²` curve has a tangent-angle lift, so
-- Hopf's theorem applies to it; its curvature integrates to `2π`.
example {r : ℝ → Plane} (hr : IsPositiveSimpleClosedUnitSpeedCurve r) (h2 : ContDiff ℝ 2 r) :
    ∃ α, IsTangentAngleLift r α ∧ totalCurvature α = 2 * Real.pi :=
  let ⟨α, hα⟩ := PlaneCurve.exists_isTangentAngleLift h2 hr.unit_speed
  ⟨α, hα, hopf_umlaufsatz hr hα⟩

example {r : ℝ → Plane} (hr : IsPositiveSimpleClosedUnitSpeedCurve r) (h2 : ContDiff ℝ 2 r) :
    ∫ t in (0 : ℝ)..period, det2 (velocity r t) (deriv (velocity r) t) = 2 * Real.pi :=
  PlaneCurve.integral_det2_velocity_eq_two_pi hr h2

/-! ### Straight lines -/

/-- The velocity of the line `t ↦ t • v + p` is the constant `v`. -/
private theorem velocity_line (v p : Plane) : velocity (fun t : ℝ => t • v + p) = fun _ => v :=
  funext fun t => by
    have h : HasDerivAt (fun t : ℝ => t • v + p) ((1 : ℝ) • v) t :=
      ((hasDerivAt_id t).smul_const v).add_const p
    rw [one_smul] at h
    exact h.deriv

private theorem contDiff_line (v p : Plane) : ContDiff ℝ 2 fun t : ℝ => t • v + p := by
  fun_prop

-- Two unit-speed lines are congruent by a rotation followed by a translation.
example (u v p p' : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ R : Plane ≃ₗᵢ[ℝ] Plane, LinearMap.det (R : Plane →ₗ[ℝ] Plane) = 1 ∧
      ∃ q : Plane, ∀ t : ℝ, t • v + p' = R (t • u + p) + q := by
  refine (PlaneCurve.det2_velocity_eq_iff_exists_rotation (contDiff_line u p)
    (contDiff_line v p') (fun t => by rw [velocity_line]; exact hu)
    (fun t => by rw [velocity_line]; exact hv)).1 fun t => ?_
  rw [velocity_line, velocity_line, deriv_const', deriv_const']
  simp [det2]

-- A line has a constant continuous tangent angle.
example (θ₀ : ℝ) (p : Plane) :
    PlaneCurve.IsContinuousTangentAngle
      (fun t : ℝ => t • !₂[Real.cos θ₀, Real.sin θ₀] + p) fun _ => θ₀ := by
  refine ⟨continuous_const, fun t => ?_⟩
  rw [velocity_line]
  have : ‖!₂[Real.cos θ₀, Real.sin θ₀]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  rw [this, one_smul]

/-! ### The unit circle and its reflection -/

private theorem hasDerivAt_toLp {u : ℝ → Fin 2 → ℝ} {u' : Fin 2 → ℝ} {t : ℝ}
    (h : HasDerivAt u u' t) :
    HasDerivAt (fun s => (WithLp.toLp 2 (u s) : Plane)) (WithLp.toLp 2 u') t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

private theorem hasDerivAt_vec {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => !₂[a s, b s]) !₂[a', b'] t :=
  hasDerivAt_toLp (hasDerivAt_pi.mpr fun i => by fin_cases i <;> simpa)

/-- The unit circle, traversed counterclockwise at unit speed. -/
private noncomputable def circle (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]

/-- The unit circle, traversed clockwise at unit speed: the reflection of `circle` in the first
axis. -/
private noncomputable def circle' (t : ℝ) : Plane := !₂[Real.cos t, -Real.sin t]

private theorem velocity_circle : velocity circle = fun t => !₂[-Real.sin t, Real.cos t] :=
  funext fun t => (hasDerivAt_vec (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)).deriv

private theorem velocity_circle' : velocity circle' = fun t => !₂[-Real.sin t, -Real.cos t] :=
  funext fun t => (hasDerivAt_vec (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t).neg).deriv

private theorem norm_vec (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : ‖!₂[a, b]‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [h]

-- The signed curvature of the counterclockwise circle is `1`, that of its reflection `-1`.
example (t : ℝ) : det2 (velocity circle t) (deriv (velocity circle) t) = 1 := by
  rw [velocity_circle, (hasDerivAt_vec (a := fun s => -Real.sin s) (Real.hasDerivAt_sin t).neg
    (Real.hasDerivAt_cos t)).deriv]
  simp [det2]
  nlinarith [Real.sin_sq_add_cos_sq t]

example (t : ℝ) : det2 (velocity circle' t) (deriv (velocity circle') t) = -1 := by
  rw [velocity_circle', (hasDerivAt_vec (a := fun s => -Real.sin s) (b := fun s => -Real.cos s)
    (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t).neg).deriv]
  simp [det2]
  nlinarith [Real.sin_sq_add_cos_sq t]

-- `t ↦ t + π/2` is a continuous tangent angle of the circle, and its rotation index is `1`.
private theorem isContinuousTangentAngle_circle :
    PlaneCurve.IsContinuousTangentAngle circle fun t => t + Real.pi / 2 := by
  refine ⟨by fun_prop, fun t => ?_⟩
  rw [velocity_circle, norm_vec _ _ (by nlinarith [Real.sin_sq_add_cos_sq t]), one_smul,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

example : ∃ k : ℤ, k = 1 ∧ ∀ θ, PlaneCurve.IsContinuousTangentAngle circle θ → ∀ t,
    θ (t + 2 * Real.pi) - θ t = 2 * Real.pi * k := by
  obtain ⟨k, hk⟩ := PlaneCurve.exists_int_tangentAngle_add_sub (γ := circle) (L := 2 * Real.pi)
    (fun t h => by
      have := norm_vec (-Real.sin t) (Real.cos t) (by nlinarith [Real.sin_sq_add_cos_sq t])
      rw [velocity_circle] at h; simp only at h; rw [h, norm_zero] at this
      exact zero_ne_one this)
    (fun t => by simp [velocity_circle, Real.sin_add_two_pi, Real.cos_add_two_pi])
  refine ⟨k, ?_, hk⟩
  have h := hk _ isContinuousTangentAngle_circle 0
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have : (k : ℝ) = 1 := by
    have h' : 2 * Real.pi * (k : ℝ) = 2 * Real.pi * 1 := by rw [← h]; ring
    exact mul_left_cancel₀ hpi h'
  exact_mod_cast this

end MathlibExtTest.Geometry.PlaneCurves
