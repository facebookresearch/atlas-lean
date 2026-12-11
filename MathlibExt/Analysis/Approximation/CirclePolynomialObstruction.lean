/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The polynomial approximation obstruction on the unit circle

Polynomials have zero contour integral. Conjugation agrees with the reciprocal on the unit circle,
so its contour integral is nonzero. The length estimate for the contour integral turns this
obstruction into an exact best uniform error.
-/

public section

open Set Metric Polynomial Real
open scoped ComplexConjugate

namespace Complex

private theorem unit_integral_conj : (∮ z in C(0, 1), conj z) = 2 * π * I := by
  have he : EqOn (fun z : ℂ => conj z) (fun z => (z - 0)⁻¹) (sphere 0 1) := by
    intro z hz
    simpa only [sub_zero] using (inv_eq_conj (mem_sphere_zero_iff_norm.mp hz)).symm
  rw [circleIntegral.integral_congr zero_le_one he]
  exact circleIntegral.integral_sub_inv_of_mem_ball (by simp)

/-- **The best polynomial error for conjugation on the unit circle is one.**
There exists a complex polynomial $p$ with $|\overline z-p(z)|\le E$ at every point of the unit
circle if and only if $E\ge1$. In particular the zero polynomial attains the best possible error.

Source: Non-density of the polynomials on the unit circle is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.9(d),
p. 190. The exact error and an attaining polynomial are derived here. -/
theorem exists_polynomial_approx_conj_on_circle_iff (E : ℝ) :
    (∃ p : ℂ[X], ∀ z ∈ sphere (0 : ℂ) 1, ‖conj z - p.eval z‖ ≤ E) ↔ 1 ≤ E := by
  constructor
  · rintro ⟨p, hp⟩
    have hpoly : (∮ z in C(0, 1), p.eval z) = 0 :=
      p.differentiable.diffContOnCl.circleIntegral_eq_zero zero_le_one
    have h := circleIntegral.norm_integral_le_of_norm_le_const zero_le_one hp
    rw [circleIntegral.integral_sub (continuous_conj.continuousOn.circleIntegrable zero_le_one)
      (p.differentiable.continuous.continuousOn.circleIntegrable zero_le_one), unit_integral_conj,
      hpoly, sub_zero] at h
    have hπ : 0 < 2 * π := by positivity
    have hn : ‖2 * (π : ℂ) * I‖ = 2 * π := by simp [abs_of_pos pi_pos]
    rw [hn, mul_one] at h
    exact (mul_le_mul_iff_right₀ hπ).mp (by simpa only [mul_one] using h)
  · intro hE
    exact ⟨0, fun z hz => by simpa [mem_sphere_zero_iff_norm.mp hz] using hE⟩

/-- **Contour integrals obstruct polynomial density on the unit circle.**
On the counterclockwise unit circle every nonnegative monomial and every polynomial in $z$ has
zero contour integral, whereas conjugation has nonzero integral. Polynomial restrictions are not
dense in the continuous complex-valued functions on the circle in the uniform metric.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.9(a–d),
p. 190. -/
theorem circle_polynomial_nondensity_and_integrals :
    (∀ n : ℕ, (∮ z in C(0, 1), z ^ n) = 0) ∧
    (∀ p : ℂ[X], (∮ z in C(0, 1), p.eval z) = 0) ∧ (∮ z in C(0, 1), conj z) ≠ 0 ∧
    ¬ Dense {f : C(sphere (0 : ℂ) 1, ℂ) | ∃ p : ℂ[X], ∀ z, f z = p.eval (z : ℂ)} := by
  have hpoly (p : ℂ[X]) : (∮ z in C(0, 1), p.eval z) = 0 :=
    p.differentiable.diffContOnCl.circleIntegral_eq_zero zero_le_one
  have hne : (2 : ℂ) * π * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero
  refine ⟨fun n => by simpa using hpoly (X ^ n), hpoly, unit_integral_conj ▸ hne, ?_⟩
  intro hd
  let c : C(sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun z => conj (z : ℂ), continuous_conj.comp continuous_subtype_val⟩
  obtain ⟨f, hf, p, hp⟩ := Metric.dense_iff.mp hd c 1 zero_lt_one
  have hb : dist c f < 1 := by simpa only [mem_ball, dist_comm f c] using hf
  have he : 1 ≤ dist c f := (exists_polynomial_approx_conj_on_circle_iff _).mp ⟨p, fun z hz => by
    let w : sphere (0 : ℂ) 1 := ⟨z, hz⟩
    have hh := ContinuousMap.dist_apply_le_dist (f := c) (g := f) w
    simpa only [hp w, dist_eq_norm, c, w, ContinuousMap.coe_mk] using hh⟩
  exact hb.not_ge he

end Complex
