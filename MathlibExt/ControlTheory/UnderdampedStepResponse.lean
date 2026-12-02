/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Underdamped second-order step response

The decaying sinusoidal formula, its velocity, and the forced second-order equation are
expressed in terms of the decay rate and damped angular frequency. The standard physical
parameters are a positive natural angular frequency and a damping ratio between zero and one.

## References

* K. J. Åström and R. M. Murray, *Feedback Systems*, 2nd ed., §7.3, equations (7.22)–(7.25).
-/

@[expose] public section

namespace ControlTheory.UnderdampedStep

open Set

/-- The damped angular frequency `ω √(1 - ζ²)` for natural angular frequency `ω` and damping
ratio `ζ`. This total formula is zero when `|ζ| ≥ 1`, since the real square root is zero on
nonpositive inputs. -/
noncomputable def frequency (ω ζ : ℝ) : ℝ := ω * Real.sqrt (1 - ζ ^ 2)

/-- The step-response formula with decay rate `a` and damped angular frequency `b`:
`1 - exp (-a * t) * (cos (b * t) + (a / b) * sin (b * t))`. At `b = 0`, totalized division
gives `1 - exp (-a * t)`, not the critically damped formula `1 - exp (-a * t) * (1 + a * t)`
in general. -/
noncomputable def response (a b t : ℝ) : ℝ :=
  1 - Real.exp (-a * t) * (Real.cos (b * t) + (a / b) * Real.sin (b * t))

/-- The velocity formula `((a² + b²) / b) * exp (-a * t) * sin (b * t)`, which is the derivative
of the displacement formula when `b ≠ 0`. At `b = 0` it is zero; this is not in general the
derivative of the totalized displacement `1 - exp (-a * t)` at that frequency. -/
noncomputable def velocity (a b t : ℝ) : ℝ :=
  ((a ^ 2 + b ^ 2) / b) * Real.exp (-a * t) * Real.sin (b * t)

/-- The half-line unit-step initial-value problem, with displacement `x` and velocity `v`.
Both initial values are zero; the derivatives are taken within the nonnegative half-line,
including the right derivatives at zero. The acceleration is `ω² - 2ζωv - ω²x`. -/
def IsSolution (ω ζ : ℝ) (x v : ℝ → ℝ) : Prop :=
  x 0 = 0 ∧ v 0 = 0 ∧
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (v t) (Ici 0) t ∧
        HasDerivWithinAt v (ω ^ 2 - 2 * ζ * ω * v t - ω ^ 2 * x t) (Ici 0) t

/-- The damped angular frequency is positive at positive `ω` and `0 < ζ < 1`. -/
theorem frequency_pos {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    0 < frequency ω ζ := by
  have h : 0 < 1 - ζ ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hζ₁) (show 0 < 1 + ζ by linarith)]
  exact mul_pos hω (Real.sqrt_pos.2 h)

private theorem rate_sq_add_frequency_sq (ω : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    (ζ * ω) ^ 2 + frequency ω ζ ^ 2 = ω ^ 2 := by
  have h : 0 ≤ 1 - ζ ^ 2 := by nlinarith [mul_pos (sub_pos.2 hζ₁) (show 0 < 1 + ζ by linarith)]
  simp only [frequency, mul_pow, Real.sq_sqrt h]
  ring

/-- The step-response displacement at time zero is zero for every rate and frequency. -/
@[simp] theorem response_zero (a b : ℝ) : response a b 0 = 0 := by simp [response]

/-- The step-response velocity at time zero is zero for every rate and frequency. -/
@[simp] theorem velocity_zero (a b : ℝ) : velocity a b 0 = 0 := by simp [velocity]

private theorem exp_deriv (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t := by
  simpa using ((hasDerivAt_id t).const_mul (-a)).exp

private theorem sin_deriv (b t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (b * s)) (Real.cos (b * t) * b) t := by
  simpa [Function.comp_def] using (Real.hasDerivAt_sin (b * t)).comp t
    ((hasDerivAt_id t).const_mul b)

private theorem cos_deriv (b t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (b * s)) (-Real.sin (b * t) * b) t := by
  simpa [Function.comp_def] using (Real.hasDerivAt_cos (b * t)).comp t
    ((hasDerivAt_id t).const_mul b)

/-- At every real time, the derivative of the closed-form displacement is the velocity
formula when the damped angular frequency `b` is nonzero. -/
theorem hasDerivAt_response (a : ℝ) {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    HasDerivAt (response a b) (velocity a b t) t := by
  unfold response velocity
  convert (((exp_deriv a t).mul ((cos_deriv b t).add
    ((sin_deriv b t).const_mul (a / b)))).const_sub 1) using 1
  simp only [Pi.add_apply]
  field_simp [hb]
  ring

/-- At every real time, the derivative of the velocity obeys the forced equation with
acceleration `(a² + b²) - 2a v - (a² + b²) x` when `b` is nonzero. -/
theorem hasDerivAt_velocity (a : ℝ) {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    HasDerivAt (velocity a b)
      (a ^ 2 + b ^ 2 - 2 * a * velocity a b t - (a ^ 2 + b ^ 2) * response a b t) t := by
  have hd := (((exp_deriv a t).const_mul ((a ^ 2 + b ^ 2) / b)).mul (sin_deriv b t))
  unfold velocity response
  convert hd using 1
  field_simp [hb]
  ring

/-- At positive natural frequency and `0 < ζ < 1`, the closed-form displacement and velocity
satisfy the forced initial-value problem on the nonnegative half-line. -/
theorem response_isSolution {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    IsSolution ω ζ (response (ζ * ω) (frequency ω ζ)) (velocity (ζ * ω) (frequency ω ζ)) := by
  refine ⟨response_zero _ _, velocity_zero _ _, fun t _ => ⟨?_, ?_⟩⟩
  · exact (hasDerivAt_response _ (ne_of_gt (frequency_pos hω hζ hζ₁)) t).hasDerivWithinAt
  · have hd := hasDerivAt_velocity (ζ * ω) (ne_of_gt (frequency_pos hω hζ hζ₁)) t
    rw [rate_sq_add_frequency_sq ω hζ hζ₁] at hd
    convert hd.hasDerivWithinAt using 1
    ring

/-- At nonzero damped frequency `b`, the response at `π / b` equals
`1 + exp (-a * (π / b))`. -/
theorem response_at_pi_div (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    response a b (Real.pi / b) = 1 + Real.exp (-a * (Real.pi / b)) := by
  have h : b * (Real.pi / b) = Real.pi := by field_simp
  simp [response, h, sub_eq_add_neg]

/-- For positive damped frequency `b`, the first positive time at which the velocity
vanishes is `π / b`, independently of the decay rate `a`. -/
theorem isLeast_positive_velocity_zero (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsLeast {t : ℝ | 0 < t ∧ velocity a b t = 0} (Real.pi / b) := by
  have h : b * (Real.pi / b) = Real.pi := by field_simp
  refine ⟨⟨div_pos Real.pi_pos hb, by simp [velocity, h]⟩, ?_⟩
  intro t ht
  by_contra! hlt
  have hs : 0 < Real.sin (b * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hb ht.1)
      (by simpa only [mul_comm b t] using (lt_div_iff₀ hb).1 hlt)
  have hsq : 0 < a ^ 2 + b ^ 2 := by nlinarith [mul_pos hb hb, sq_nonneg a]
  exact (ne_of_gt (mul_pos (mul_pos (div_pos hsq hb) (Real.exp_pos _)) hs)) ht.2

/-- The closed-form displacement is `1 - (exp (-ζω t) / r) * sin (b * t + arccos ζ)` for
`r = √(1 - ζ²)` and `b = ω * r`, when `ω > 0` and `0 < ζ < 1`. -/
theorem response_eq_phase {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hζ₁ : ζ < 1) (t : ℝ) :
    response (ζ * ω) (frequency ω ζ) t =
      1 - (Real.exp (-(ζ * ω) * t) / Real.sqrt (1 - ζ ^ 2)) *
        Real.sin (frequency ω ζ * t + Real.arccos ζ) := by
  have hr : 0 < Real.sqrt (1 - ζ ^ 2) := Real.sqrt_pos.2 (by
    nlinarith [mul_pos (sub_pos.2 hζ₁) (show 0 < 1 + ζ by linarith)])
  rw [Real.sin_add, Real.cos_arccos (by linarith) hζ₁.le, Real.sin_arccos]
  unfold response frequency
  field_simp [ne_of_gt hr, ne_of_gt hω]
  ring

end ControlTheory.UnderdampedStep
