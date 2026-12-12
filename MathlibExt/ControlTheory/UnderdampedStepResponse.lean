/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Underdamped second-order step response

The decaying sinusoidal formula, its velocity, and the forced second-order equation are
expressed in terms of the decay rate and damped angular frequency. The standard physical
parameters are a positive natural angular frequency and a damping ratio between zero and one.

## References

* K. J. Åström and R. M. Murray, *Feedback Systems*, 2nd ed., §7.3, equations (7.22)–(7.25)
  and Table 7.1, pp. 7-17–7-20 of the electronic edition.
  https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-statefbk_24Jul2020.pdf
-/

@[expose] public section

namespace ControlTheory.UnderdampedStep

open Filter Set
open scoped Topology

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

-- For any solution of the homogeneous equation, this energy can only decrease.
private theorem energy_antitone {ω ζ : ℝ} (hω : 0 ≤ ω) (hζ : 0 ≤ ζ) {p q : ℝ → ℝ}
    (hp : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (q t) (Ici 0) t)
    (hq : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt q (-2 * ζ * ω * q t - ω ^ 2 * p t) (Ici 0) t) :
    AntitoneOn (fun t => ω ^ 2 * p t ^ 2 + q t ^ 2) (Ici 0) := by
  have hD (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun s => ω ^ 2 * p s ^ 2 + q s ^ 2)
        (-(4 * ζ * ω * q t ^ 2)) (Ici 0) t := by
    have he := (((hp t ht).pow 2).const_mul (ω ^ 2)).add ((hq t ht).pow 2)
    convert he using 1 <;> norm_num <;> ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun t ht => (hD t ht).continuousWithinAt)
    (fun t ht => (hD t (interior_subset ht)).differentiableWithinAt) ?_
  intro t ht
  have ht' : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
  rw [((hD t ht'.le).hasDerivAt (Ici_mem_nhds ht')).deriv]
  exact neg_nonpos.mpr (by positivity)

-- The difference of two solutions starts with zero energy, and hence stays zero.
private theorem eqOn_of_isSolution {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 ≤ ζ) {x v y u : ℝ → ℝ}
    (hX : IsSolution ω ζ x v) (hY : IsSolution ω ζ y u) :
    EqOn y x (Ici 0) ∧ EqOn u v (Ici 0) := by
  let p (t : ℝ) := y t - x t
  let q (t : ℝ) := u t - v t
  have hp (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt p (q t) (Ici 0) t :=
    (hY.2.2 t ht).1.sub (hX.2.2 t ht).1
  have hq (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt q (-2 * ζ * ω * q t - ω ^ 2 * p t) (Ici 0) t := by
    convert (hY.2.2 t ht).2.sub (hX.2.2 t ht).2 using 1 <;> dsimp [p, q] <;> ring
  have hE := energy_antitone hω.le hζ hp hq
  have hp₀ : p 0 = 0 := by simp [p, hY.1, hX.1]
  have hq₀ : q 0 = 0 := by simp [q, hY.2.1, hX.2.1]
  have hzero (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : p t = 0 ∧ q t = 0 := by
    have he := hE (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
    change ω ^ 2 * p t ^ 2 + q t ^ 2 ≤ ω ^ 2 * p 0 ^ 2 + q 0 ^ 2 at he
    simp only [hp₀, hq₀, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at he
    have hp₂ : p t ^ 2 ≤ 0 := le_of_mul_le_mul_left
      (show ω ^ 2 * p t ^ 2 ≤ ω ^ 2 * 0 by linarith only [he, sq_nonneg (q t)])
      (sq_pos_of_pos hω)
    have hq₂ : q t ^ 2 ≤ 0 := by
      linarith only [he, mul_nonneg (sq_nonneg ω) (sq_nonneg (p t))]
    exact ⟨eq_zero_of_pow_eq_zero (le_antisymm hp₂ (sq_nonneg _)),
      eq_zero_of_pow_eq_zero (le_antisymm hq₂ (sq_nonneg _))⟩
  exact ⟨fun t ht => sub_eq_zero.mp (hzero t ht).1,
    fun t ht => sub_eq_zero.mp (hzero t ht).2⟩

/-- **Step response and overshoot of an underdamped second-order system.** At natural
angular frequency `ω > 0` and damping ratio `0 < ζ < 1`, the unit-step equation
`x'' + 2ζω x' + ω²x = ω²` with `x(0) = x'(0) = 0` has a unique displacement and
velocity on the nonnegative half-line (including right derivatives at zero).
For `r = √(1 - ζ²)` and `b = ω r`, the displacement is
`1 - exp (-ζω t) * (cos (b t) + (ζ / r) * sin (b t))`, equivalently
`1 - (exp (-ζω t) / r) * sin (b t + arccos ζ)`. Its velocity is
`(ω / r) * exp (-ζω t) * sin (b t)`. The displacement tends to one. It attains its
maximum on the half-line at its first positive stationary point `π / b`, with overshoot
`exp (-πζ / r)`.
See Åström and Murray, *Feedback Systems*, 2nd ed., §7.3, equations (7.22)–(7.25)
and Table 7.1. -/
theorem solution_and_overshoot {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    let r := Real.sqrt (1 - ζ ^ 2)
    let b := frequency ω ζ
    let a := ζ * ω
    let x := response a b
    let v := velocity a b
    IsSolution ω ζ x v ∧
      (∀ y u : ℝ → ℝ, IsSolution ω ζ y u → EqOn y x (Ici 0) ∧ EqOn u v (Ici 0)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t = 1 - Real.exp (-a * t) * (Real.cos (b * t) + (ζ / r) * Real.sin (b * t)) ∧
        x t = 1 - (Real.exp (-a * t) / r) * Real.sin (b * t + Real.arccos ζ) ∧
        v t = (ω / r) * Real.exp (-a * t) * Real.sin (b * t)) ∧
      Tendsto x atTop (𝓝 1) ∧
      IsLeast {t : ℝ | 0 < t ∧ v t = 0} (Real.pi / b) ∧
      (Real.pi / b) ∈ Ici (0 : ℝ) ∧ IsMaxOn x (Ici 0) (Real.pi / b) ∧
      x (Real.pi / b) - 1 = Real.exp (-(Real.pi * ζ) / r) := by
  intro r b a x v
  have hr : 0 < r := Real.sqrt_pos.2 (by
    nlinarith [mul_pos (sub_pos.2 hζ₁) (show 0 < 1 + ζ by linarith)])
  have ha : 0 < a := mul_pos hζ hω
  have hb : 0 < b := frequency_pos hω hζ hζ₁
  have hab : a / b = ζ / r := by
    change (ζ * ω) / (ω * r) = ζ / r
    field_simp [hω.ne', hr.ne'] <;> ring
  have hcoef : (a ^ 2 + b ^ 2) / b = ω / r := by
    change ((ζ * ω) ^ 2 + frequency ω ζ ^ 2) / frequency ω ζ = ω / r
    rw [rate_sq_add_frequency_sq ω hζ hζ₁]
    change ω ^ 2 / (ω * r) = ω / r
    field_simp [hω.ne', hr.ne'] <;> ring
  have hX : IsSolution ω ζ x v := response_isSolution hω hζ hζ₁
  let p := Real.pi / b
  have hp : 0 < p := div_pos Real.pi_pos hb
  have hpX : x p = 1 + Real.exp (-a * p) := response_at_pi_div a hb.ne'
  have hleast : IsLeast {t : ℝ | 0 < t ∧ v t = 0} p := isLeast_positive_velocity_zero a hb
  have hphase (t : ℝ) : x t = 1 - (Real.exp (-a * t) / r) *
      Real.sin (b * t + Real.arccos ζ) := response_eq_phase hω hζ hζ₁ t
  refine ⟨hX, fun y u hY => eqOn_of_isSolution hω hζ.le hX hY, ?_, ?_, hleast, hp.le, ?_, ?_⟩
  · intro t _
    refine ⟨?_, hphase t, ?_⟩
    · change 1 - Real.exp (-a * t) * (Real.cos (b * t) + (a / b) * Real.sin (b * t)) = _
      rw [hab]
    · change ((a ^ 2 + b ^ 2) / b) * Real.exp (-a * t) * Real.sin (b * t) = _
      rw [hcoef]
  · have hscale : Tendsto (fun t : ℝ => a * t) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
    have he : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
    have hdecay : Tendsto (fun t : ℝ => Real.exp (-a * t) / r) atTop (𝓝 0) := by
      simpa only [zero_div] using he.div_const r
    have hosc : Tendsto (fun t : ℝ => (Real.exp (-a * t) / r) * Real.sin (b * t + Real.arccos ζ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun t => ?_) hdecay
      have hnn := div_nonneg (Real.exp_pos (-a * t)).le hr.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      calc
        _ ≤ (Real.exp (-a * t) / r) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hnn
        _ = _ := mul_one _
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub hosc
    rw [sub_zero] at h
    exact h.congr fun t => (hphase t).symm
  · -- Before the first peak, the velocity is nonnegative.
    have hd (t : ℝ) : HasDerivAt x (v t) t := hasDerivAt_response a hb.ne' t
    have hmono : MonotoneOn x (Icc 0 p) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Icc 0 p := interior_subset ht
      have hsin : 0 ≤ Real.sin (b * t) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hb.le ht'.1) (by simpa only [mul_comm b t] using (le_div_iff₀ hb).1 ht'.2)
      rw [(hd t).deriv]
      change 0 ≤ ((a ^ 2 + b ^ 2) / b) * Real.exp (-a * t) * Real.sin (b * t)
      rw [hcoef]
      exact mul_nonneg (mul_nonneg (div_pos hω hr).le (Real.exp_pos _).le) hsin
    -- After the peak, energy about the equilibrium bounds the remaining displacement.
    have hE := energy_antitone hω.le hζ.le (p := fun t => x t - 1) (q := v)
      (fun t ht => (hX.2.2 t ht).1.sub_const 1) (fun t ht => by
        convert (hX.2.2 t ht).2 using 1 <;> ring)
    change ∀ ⦃t : ℝ⦄, t ∈ Ici (0 : ℝ) → x t ≤ x p
    intro t ht
    by_cases htp : t ≤ p
    · exact hmono ⟨ht, htp⟩ ⟨hp.le, le_rfl⟩ htp
    · have he := hE hp.le ht (le_of_lt (lt_of_not_ge htp))
      change ω ^ 2 * (x t - 1) ^ 2 + v t ^ 2 ≤ ω ^ 2 * (x p - 1) ^ 2 + v p ^ 2 at he
      rw [hleast.1.2, hpX, show 1 + Real.exp (-a * p) - 1 = Real.exp (-a * p) by ring] at he
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at he
      have hsq : (x t - 1) ^ 2 ≤ Real.exp (-a * p) ^ 2 := le_of_mul_le_mul_left
        (by linarith only [he, sq_nonneg (v t)]) (sq_pos_of_pos hω)
      by_cases hxt : x t - 1 ≤ 0
      · linarith only [hxt, hpX, Real.exp_pos (-a * p)]
      · have hle := (sq_le_sq₀ (lt_of_not_ge hxt).le (Real.exp_pos _).le).mp hsq
        linarith only [hle, hpX]
  · have he : -a * p = -(Real.pi * ζ) / r := by
      change -(ζ * ω) * (Real.pi / (ω * r)) = -(Real.pi * ζ) / r
      field_simp [hω.ne', hr.ne'] <;> ring
    change x p - 1 = _
    rw [hpX, he]
    ring

end ControlTheory.UnderdampedStep
