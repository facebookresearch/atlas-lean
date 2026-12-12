/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Meromorphic.Order
public import MathlibExt.Analysis.Complex.Residue
import Mathlib.Tactic

/-!
# The order and residue of a differential in a cusp parameter

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Lemma 4.11(b).
-/

namespace Complex
open Function.Periodic Metric Set Real
open scoped Real Topology

private lemma qparam_deriv (h : ℝ) (z : ℂ) :
    deriv (qParam h) z = qParam h z * (2 * π * I / h) := by
  have H := (((hasDerivAt_id z).const_mul (2 * π * I : ℂ)).div_const (h : ℂ)).cexp
  unfold qParam
  simpa using H.deriv

/-- **A cusp coordinate shifts the order of a differential and determines its residue.**
For the exponential parameter of width $h$, the differential with upstairs coefficient $F(q)$
has downstairs coefficient $(h/2\pi i)^kF(q)/q^k$. Its order at the cusp is shifted by $-k$.
For one differential the residue is $h/2\pi i$ times the constant Laurent coefficient (the circle
mean). At a holomorphic cusp it therefore vanishes exactly when the constant term vanishes.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
version 1.31, Lemma 4.11(b), p. 52. The residue statements are derived here from this pullback
formula. -/
public theorem cusp_parameter_differential_order_and_residue (h : ℝ) (hh : 0 < h) (k : ℕ)
    (F : ℂ → ℂ) (hF : MeromorphicAt F 0) (m : ℤ) (hm : meromorphicOrderAt F 0 = m) :
    let c := (h : ℂ) / (2 * π * I)
    let g := fun j : ℕ => fun q : ℂ => c ^ j * F q / q ^ j
    (∀ z : ℂ, g k (qParam h z) * deriv (qParam h) z ^ k = F (qParam h z)) ∧
      meromorphicOrderAt (g k) 0 = ((m - (k : ℤ) : ℤ) : WithTop ℤ) ∧
      (∀ r : ℝ, 0 < r → DifferentiableOn ℂ F (closedBall 0 r \ {0}) →
        residue (g 1) 0 = c * circleAverage F 0 r) ∧
      (AnalyticAt ℂ F 0 → residue (g 1) 0 = c * F 0 ∧ (residue (g 1) 0 = 0 ↔ F 0 = 0)) := by
  intro c g
  have hc : c ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hh.ne') two_pi_I_ne_zero
  have ord : meromorphicOrderAt ((id : ℂ → ℂ) ^ k) 0 = (k : WithTop ℤ) := by
    rw [meromorphicOrderAt_pow (by fun_prop), meromorphicOrderAt_id]; simp
  have res (r : ℝ) (hr : 0 < r) (hf : DifferentiableOn ℂ F (closedBall 0 r \ {0})) :
      residue (g 1) 0 = c * circleAverage F 0 r := by
    have hd : DifferentiableOn ℂ (g 1) (closedBall 0 r \ {0}) := by
      intro z hz; simp only [g, pow_one]
      exact ((hf z hz).const_mul c).div differentiableWithinAt_id hz.2
    rw [residue_eq_circleIntegral hd hr (Subset.rfl), circleAverage_eq_circleIntegral hr.ne']
    simp only [g,pow_one,smul_eq_mul,sub_zero]
    have eq : (fun z : ℂ => c * F z / z) = fun z => c * (z⁻¹ * F z) := by
      funext z; rw [div_eq_mul_inv]; ring
    rw [eq,circleIntegral.integral_const_mul]; ring
  refine ⟨?_, ?_, res, ?_⟩
  · intro z; rw [qparam_deriv]
    have e : c * (2 * π * I / h) = 1 := by
      dsimp [c]; field_simp [two_pi_I_ne_zero,ofReal_ne_zero.mpr hh.ne']
    have hq := qParam_ne_zero (h := h) z
    dsimp only [g]; rw [mul_pow,div_mul_eq_mul_div, mul_comm (qParam h z ^ k),
      ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
    calc _ = (c * (2 * π * I / h)) ^ k * F (qParam h z) := by rw [mul_pow]; ring
         _ = _ := by rw [e,one_pow,one_mul]
  · change meromorphicOrderAt (((fun _ : ℂ => c ^ k) * F) / (id : ℂ → ℂ) ^ k) 0 = _
    rw [meromorphicOrderAt_div ((MeromorphicAt.const _ _).mul hF) (by fun_prop),
      meromorphicOrderAt_mul (MeromorphicAt.const _ _) hF,meromorphicOrderAt_const,
      ite_eq_right (pow_ne_zero _ hc),zero_add,hm,ord]; rfl
  · intro ha; obtain ⟨s,hs,hsF⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
    let r := s/2; have hr : 0 < r := half_pos hs
    have hf : DifferentiableOn ℂ F (closedBall 0 r) := fun z hz =>
      (hsF (closedBall_subset_ball (half_lt_self hs) hz)).differentiableAt.differentiableWithinAt
    have eq := res r hr (hf.mono sdiff_subset)
    have hav : circleAverage F 0 r = F 0 := by
      apply DiffContOnCl.circleAverage
      rw [abs_of_pos hr]; exact (hf.mono closure_ball_subset_closedBall).diffContOnCl
    rw [hav] at eq
    exact ⟨eq,by rw [eq,mul_eq_zero,or_iff_right hc]⟩

end Complex
