/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.NormDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Velocities and accelerations realizable on the unit sphere

The sphere fixes the radial component of acceleration once the velocity is given, but the
component tangent to the sphere can be chosen freely.
-/

public section

open MathlibExt.Analysis.InnerProductSpace.NormDerivative Set
open scoped ContDiff RealInnerProductSpace

namespace SphereAcceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **First and second derivative constraints for a curve on the unit sphere.**
If $\gamma:\mathbb R\to E$ is differentiable in a real inner product space, stays on the unit
sphere, and its velocity is differentiable at $t$, then $\langle\gamma(t),\gamma'(t)\rangle=0$
and $\langle\gamma(t),\gamma''(t)\rangle=-\|\gamma'(t)\|^2$.

Source: velocity orthogonality is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise 8.3.12, p. 45, in
Euclidean space. The second derivative constraint in a real inner product space is derived here. -/
theorem derivative_constraints {γ : ℝ → E} (hd : Differentiable ℝ γ) (hs : ∀ s, ‖γ s‖ = 1)
    {t : ℝ} (ha : DifferentiableAt ℝ (deriv γ) t) :
    ⟪γ t, deriv γ t⟫ = 0 ∧ ⟪γ t, deriv (deriv γ) t⟫ = -‖deriv γ t‖ ^ 2 := by
  have hv (s) : ⟪γ s, deriv γ s⟫ = 0 :=
    re_inner_self_deriv_eq_zero_of_forall_norm_eq_one (K := ℝ) hd hs s
  have H := deriv_inner_apply ℝ (hd t) ha
  rw [funext hv, deriv_const, real_inner_self_eq_norm_sq] at H
  exact ⟨hv t, by linarith⟩

private theorem realize {p v a : E} (hp : ‖p‖ = 1) (hv : ⟪p, v⟫ = 0)
    (ha : ⟪p, a⟫ = -‖v‖ ^ 2) : ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧
      γ 0 = p ∧ deriv γ 0 = v ∧ deriv (deriv γ) 0 = a := by
  let w := a + ‖v‖ ^ 2 • p
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hw : ⟪p, w⟫ = 0 := by
    simp only [w, inner_add_right, real_inner_smul_right, ha, hpp, mul_one, neg_add_cancel]
  let q (t : ℝ) := p + t • v + (t ^ 2 / 2) • w
  have hq (t) : q t ≠ 0 := by
    have H : ⟪p, q t⟫ = 1 := by
      simp only [q, inner_add_right, real_inner_smul_right, hpp, hv, hw, mul_zero, add_zero]
    intro h; simp [h] at H
  have hqS : ContDiff ℝ ∞ q := by dsimp [q]; fun_prop
  have hqD (t : ℝ) : HasDerivAt q (v + t • w) t := by
    have H := ((hasDerivAt_id t).smul_const v).const_add p
    have K : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id t).fun_pow 2).div_const 2 using 1 <;> simp
    simpa only [q, Pi.add_def, id_eq, one_smul] using H.add (K.smul_const w)
  let s (t : ℝ) := ‖q t‖⁻¹
  have hs : ContDiff ℝ ∞ s := (hqS.norm ℝ hq).inv (fun t => norm_ne_zero_iff.mpr (hq t))
  let γ (t : ℝ) := s t • q t
  have hγ : ContDiff ℝ ∞ γ := hs.smul hqS
  have sphere (t) : ‖γ t‖ = 1 := by
    simp [γ, s, norm_smul, hq t]
  have hq₀ : q 0 = p := by simp [q]
  have hs₀ : s 0 = 1 := by simp [s, hq₀, hp]
  have hγ₀ : γ 0 = p := by simp [γ, hs₀, hq₀]
  have hd (t) := (contDiff_infty_iff_deriv.mp hs).1 t
  have hdd (t) := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hs).2).1 t
  have hvel (t) : deriv γ t = s t • (v + t • w) + deriv s t • q t := by
    exact (hd t).hasDerivAt.smul (hqD t) |>.deriv
  have H := derivative_constraints (contDiff_infty_iff_deriv.mp hγ).1 sphere
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hγ).2).1 0)
  have hvel₀ : deriv γ 0 = v + deriv s 0 • p := by simp [hvel, hs₀, hq₀]
  have hs' : deriv s 0 = 0 := by
    simpa only [hγ₀, hvel₀, inner_add_right, hv, real_inner_smul_right, hpp, mul_one, zero_add]
      using H.1
  have hv₀ : deriv γ 0 = v := by simp [hvel₀, hs']
  have hvt : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hacc : deriv (deriv γ) 0 = w + deriv (deriv s) 0 • p := by
    rw [funext hvel]
    have h := ((hd 0).hasDerivAt.fun_smul hvt).add ((hdd 0).hasDerivAt.fun_smul (hqD 0))
    simpa only [Pi.add_def, hs₀, hs', hq₀, one_smul, zero_smul, add_zero,
      zero_add] using h.deriv
  have hs'' : deriv (deriv s) 0 = -‖v‖ ^ 2 := by
    simpa only [hγ₀, hv₀, hacc, inner_add_right, hw, real_inner_smul_right, hpp, mul_one, zero_add]
      using H.2
  refine ⟨γ, hγ, sphere, hγ₀, hv₀, ?_⟩
  rw [hacc, hs'']; simp [w, neg_smul, add_assoc]

/-- **Exactly which velocities and accelerations a smooth spherical curve can have.**
Let $p$ be a unit vector and $v,a$ any two vectors in a real inner product space. There is a
smooth curve $\gamma$ on the unit sphere, defined for every real time, with position $p$,
velocity $v$, and acceleration $a$ at time zero if and only if $\langle p,v\rangle=0$ and
$\langle p,a\rangle=-\|v\|^2$. In particular the velocity may be zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.12, p. 45, asks for the necessary first derivative constraint. The characterization
of pairs of derivatives and their realization by a global smooth curve are derived here. -/
theorem exists_curve_iff {p v a : E} (hp : ‖p‖ = 1) :
    (∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧
      γ 0 = p ∧ deriv γ 0 = v ∧ deriv (deriv γ) 0 = a) ↔
      ⟪p, v⟫ = 0 ∧ ⟪p, a⟫ = -‖v‖ ^ 2 := by
  refine ⟨?_, fun h => realize hp h.1 h.2⟩
  rintro ⟨γ, hγ, hs, rfl, rfl, rfl⟩
  exact derivative_constraints (contDiff_infty_iff_deriv.mp hγ).1 hs
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hγ).2).1 0)

/-- **Least acceleration at prescribed velocity on the unit sphere.**
For a unit position $p$ and any velocity $v$ orthogonal to it, the minimum of the acceleration
norm among globally smooth spherical curves with these initial data is $\|v\|^2$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.12, p. 45, poses velocity orthogonality. The sharp minimum at a point is derived here. -/
theorem least_acceleration_norm {p v : E} (hp : ‖p‖ = 1) (hv : ⟪p, v⟫ = 0) :
    IsLeast {r : ℝ | ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧
      γ 0 = p ∧ deriv γ 0 = v ∧ ‖deriv (deriv γ) 0‖ = r} (‖v‖ ^ 2) := by
  have ha : ⟪p, (-‖v‖ ^ 2) • p⟫ = -‖v‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
  obtain ⟨γ, hγ, hs, h₀, h₁, h₂⟩ := (exists_curve_iff hp).mpr ⟨hv, ha⟩
  refine ⟨⟨γ, hγ, hs, h₀, h₁, ?_⟩, ?_⟩
  · rw [h₂, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _), hp, mul_one]
  · rintro _ ⟨c, hc, hcs, hc₀, hc₁, rfl⟩
    have H := ((exists_curve_iff (a := deriv (deriv c) 0) hp).mp ⟨c, hc, hcs, hc₀, hc₁, rfl⟩).2
    have h := abs_real_inner_le_norm p (deriv (deriv c) 0)
    simpa only [H, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖), hp, one_mul] using h

end SphereAcceleration
