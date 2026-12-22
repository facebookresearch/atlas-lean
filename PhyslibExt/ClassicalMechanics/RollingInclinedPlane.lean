/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.ConservativeForceWork
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rolling without slipping down an inclined plane -/

open MeasureTheory

namespace WantedExt.Physics

/-- Let `s` be the downslope coordinate, with derivative `v u` at every point `u` between `0`
and `t`, and suppose `v` is integrable on that interval. For constant downslope force `m *
g * sin α`, the work `∫ u in 0..t, m * g * sin α * v u` equals `m * g * h`, where `h = (s
t - s 0) * sin α` is the signed vertical drop. -/
public theorem rolling_gravity_work (m g α t : ℝ) (s v : ℝ → ℝ)
    (hs : ∀ u ∈ Set.uIcc 0 t, HasDerivAt s (v u) u)
    (hv : IntervalIntegrable v volume 0 t) :
    (∫ u in (0 : ℝ)..t, m * g * Real.sin α * v u) =
      m * g * ((s t - s 0) * Real.sin α) := by
  have hgrad : ∀ x : ℝ,
      HasFDerivAt (fun y : ℝ => -(m * g * Real.sin α) * y)
        (innerSL ℝ (-(m * g * Real.sin α))) x := by
    intro x
    convert ((hasDerivAt_id x).const_mul (-(m * g * Real.sin α))).hasFDerivAt
      using 1 <;> ext <;> simp [innerSL_apply_apply]
  have hw := EarthScience.conservative_force_work_eq_potential_decrease_of_hasFDerivAt
    (U := fun x : ℝ => -(m * g * Real.sin α) * x)
    (g := fun _ : ℝ => -(m * g * Real.sin α))
    (F := fun _ : ℝ => m * g * Real.sin α)
    (γ := s) (γ' := v) (a := 0) (b := t)
    (fun _ => by simp) hgrad hs (by simpa [real_inner_comm, mul_comm] using
      (hv.const_mul (m * g * Real.sin α)))
  calc
    (∫ u in (0 : ℝ)..t, m * g * Real.sin α * v u) =
        ∫ u in (0 : ℝ)..t, inner ℝ (m * g * Real.sin α) (v u) := by
      congr 1
      ext u
      simp [mul_comm]
    _ = -(-(m * g * Real.sin α) * s t - -(m * g * Real.sin α) * s 0) := hw
    _ = m * g * ((s t - s 0) * Real.sin α) := by ring

/-- Rolling without slipping down a fixed inclined plane, in the scalar Newton–Euler model.
The body is rigid and axisymmetric, its centre of mass lies on its symmetry axis, and its
contact circle has radius `R`. The axis stays horizontal and perpendicular to steepest descent.
These geometric assumptions reduce the motion to downslope centre coordinate `s`, velocity
`v`, axial angular velocity `ω`, acceleration `a`, and angular acceleration `β`; `f` is the
signed upslope friction force. The derivative hypotheses describe the motion for `t ≥ 0`.
The contact slip velocity is `v - R * ω`, so `hRolling` expresses stationary contact.
`hForce` and `hTorque` are the tangential force and axial torque balances under uniform gravity,
with no rolling resistance or other applied force or torque. The normal reaction is
`N = m * g * cos α`. A static friction coefficient is nonnegative, and sticking is possible
precisely when the required contact force satisfies `|f| ≤ μs * N`.

With positive mass, radius and gravity, nonnegative axial inertia and `0 < α < π / 2`, set
`k = I / (m * R ^ 2)`. The downslope acceleration is constant, `g * sin α / (1 + k)`; the
required upslope friction is `k * m * g * sin α / (1 + k)`, and its static friction bound holds
iff `μs ≥ k * tan α / (1 + k)`. Starting from rest, a height drop `h ≥ 0` gives
`v ^ 2 = 2 * g * h / (1 + k)` and the nonnegative speed `sqrt (2 * g * h / (1 + k))`.
The inertias `m * R ^ 2`, `(1 / 2) * m * R ^ 2`, and `(2 / 5) * m * R ^ 2` give respectively
`k = 1`, `1 / 2`, and `2 / 5` for a thin hoop, uniform solid cylinder, and uniform solid sphere.

Sources: W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax (2016),
Section 11.1, Example 11.1, Eq. (11.4), and “Conservation of Mechanical Energy in Rolling
Motion”, https://openstax.org/books/university-physics-volume-1/pages/11-1-rolling-motion;
R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition (2010), Section 19-4, https://www.feynmanlectures.caltech.edu/I_19.html.
The gravitational work used in the energy argument is `rolling_gravity_work`, a specialization
of `EarthScience.conservative_force_work_eq_potential_decrease_of_hasFDerivAt`. -/
public theorem rolling_without_slipping_inclined_plane
    (m R I g α : ℝ) (hm : 0 < m) (hR : 0 < R) (hI : 0 ≤ I) (hg : 0 < g)
    (hα : 0 < α) (hα_lt : α < Real.pi / 2)
    (s v ω a β f : ℝ → ℝ)
    (hs : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (v t) t)
    (hv : ∀ t : ℝ, 0 ≤ t → HasDerivAt v (a t) t)
    (hω : ∀ t : ℝ, 0 ≤ t → HasDerivAt ω (β t) t)
    (hRolling : ∀ t : ℝ, 0 ≤ t → v t - R * ω t = 0)
    (hForce : ∀ t : ℝ, 0 ≤ t → m * a t = m * g * Real.sin α - f t)
    (hTorque : ∀ t : ℝ, 0 ≤ t → I * β t = R * f t) :
    let k := I / (m * R ^ 2)
    let N := m * g * Real.cos α
    (∀ t : ℝ, 0 ≤ t → a t = g * Real.sin α / (1 + k) ∧ 0 < a t) ∧
    (∀ t : ℝ, 0 ≤ t → f t = k * m * g * Real.sin α / (1 + k) ∧ 0 ≤ f t) ∧
    (∀ μs : ℝ, 0 ≤ μs →
      ((∀ t : ℝ, 0 ≤ t → |f t| ≤ μs * N) ↔ k * Real.tan α / (1 + k) ≤ μs)) ∧
    (v 0 = 0 → ∀ t : ℝ, 0 ≤ t →
      0 ≤ v t ∧ ∀ h : ℝ, 0 ≤ h → h = (s t - s 0) * Real.sin α →
        v t ^ 2 = 2 * g * h / (1 + k) ∧ v t = Real.sqrt (2 * g * h / (1 + k))) ∧
    (I = m * R ^ 2 → k = 1) ∧
    (I = (1 / 2) * m * R ^ 2 → k = 1 / 2) ∧
    (I = (2 / 5) * m * R ^ 2 → k = 2 / 5) := by
  intro k N
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hmR : 0 < m * R ^ 2 := by positivity
  have hk : 0 ≤ k := div_nonneg hI hmR.le
  have hk1 : 0 < 1 + k := by linarith
  have hN : 0 < N := by positivity
  -- Differentiating the rolling constraint on `[t, ∞)` gives `a = R β`.
  have hab (t : ℝ) (ht : 0 ≤ t) : a t = R * β t := by
    have hd : HasDerivWithinAt (fun x => v x - R * ω x) (a t - R * β t) (Set.Ici t) t :=
      ((hv t ht).sub ((hω t ht).const_mul R)).hasDerivWithinAt
    have hz : HasDerivWithinAt (fun x => v x - R * ω x) 0 (Set.Ici t) t :=
      (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr
        (fun x hx => hRolling x (le_trans ht hx)) (hRolling t ht)
    have := (uniqueDiffWithinAt_Ici t).eq_deriv _ hd hz
    linarith
  have hfa (t : ℝ) (ht : 0 ≤ t) : f t * R ^ 2 = I * a t := by
    rw [hab t ht]
    linear_combination (-R) * hTorque t ht
  have hk_eq : 1 + k = (m * R ^ 2 + I) / (m * R ^ 2) := by
    simp only [k]
    field_simp
  have ha (t : ℝ) (ht : 0 ≤ t) : a t = g * Real.sin α / (1 + k) := by
    have key : a t * (m * R ^ 2 + I) = g * Real.sin α * (m * R ^ 2) := by
      linear_combination R ^ 2 * hForce t ht - hfa t ht
    rw [hk_eq, div_div_eq_mul_div, eq_div_iff (by positivity)]
    exact key
  have hf (t : ℝ) (ht : 0 ≤ t) : f t = k * m * g * Real.sin α / (1 + k) := by
    have h1 : f t = I * a t / R ^ 2 := by
      rw [eq_div_iff (by positivity)]
      exact hfa t ht
    rw [h1, ha t ht]
    simp only [k]
    field_simp
  have hf0 : 0 ≤ k * m * g * Real.sin α / (1 + k) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk hm.le) hg.le) hsin.le) hk1.le
  refine ⟨fun t ht => ⟨ha t ht, by rw [ha t ht]; exact div_pos (mul_pos hg hsin) hk1⟩,
    fun t ht => ⟨hf t ht, (hf t ht).symm ▸ hf0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- The friction force is constant, so the bound at one time is the bound at all times.
    intro μs _
    have hkey : k * Real.tan α / (1 + k) ≤ μs ↔ k * m * g * Real.sin α / (1 + k) ≤ μs * N := by
      rw [show k * Real.tan α / (1 + k) = k * m * g * Real.sin α / (1 + k) / N by
          simp only [N]
          rw [Real.tan_eq_sin_div_cos]
          field_simp,
        div_le_iff₀ hN]
    rw [hkey]
    constructor
    · intro H
      have := H 0 le_rfl
      rwa [hf 0 le_rfl, abs_of_nonneg hf0] at this
    · intro H t ht
      rwa [hf t ht, abs_of_nonneg hf0]
  · -- From rest with constant acceleration `A`, `v t = A t` and `s t - s 0 = A t ^ 2 / 2`.
    intro hv0 t ht
    set A := g * Real.sin α / (1 + k) with hA
    have hA0 : 0 ≤ A := (div_pos (mul_pos hg hsin) hk1).le
    have hv_eq (x : ℝ) (hx : 0 ≤ x) : v x = A * x := by
      have hc := constant_of_has_deriv_right_zero (f := fun y => v y - A * y) (a := 0) (b := x)
        (fun y hy => ((hv y hy.1).continuousAt.sub
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
        (fun y hy => by
          have := ((hv y hy.1).sub ((hasDerivAt_id' y).const_mul A)).hasDerivWithinAt
            (s := Set.Ici y)
          convert this using 1
          rw [ha y hy.1]
          ring) x ⟨hx, le_rfl⟩
      simp only [hv0, mul_zero, sub_zero] at hc
      linarith
    have hs_eq : s t - s 0 = A * t ^ 2 / 2 := by
      have hc := constant_of_has_deriv_right_zero (f := fun y => s y - A * y ^ 2 / 2) (a := 0)
        (b := t)
        (fun y hy => ((hs y hy.1).continuousAt.sub
          ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const 2)).continuousWithinAt)
        (fun y hy => by
          have := ((hs y hy.1).sub
            (((hasDerivAt_pow 2 y).const_mul A).div_const 2)).hasDerivWithinAt (s := Set.Ici y)
          convert this using 1
          rw [hv_eq y hy.1]
          ring) t ⟨ht, le_rfl⟩
      norm_num at hc
      linarith
    have hvt : 0 ≤ v t := by
      rw [hv_eq t ht]
      positivity
    refine ⟨hvt, fun h _ hh => ?_⟩
    have hsq : v t ^ 2 = 2 * g * h / (1 + k) := by
      rw [hv_eq t ht, hh, hs_eq, hA]
      field_simp
    exact ⟨hsq, by rw [← hsq, Real.sqrt_sq hvt]⟩
  · intro h
    simp only [k]
    rw [h]
    field_simp
  · intro h
    simp only [k]
    rw [h]
    field_simp
  · intro h
    simp only [k]
    rw [h]
    field_simp

end WantedExt.Physics
