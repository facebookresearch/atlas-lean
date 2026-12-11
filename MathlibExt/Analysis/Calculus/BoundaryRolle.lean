/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Interior derivatives forced by boundary values

Agreement on the boundary of a compact set forces two scalar functions to have matching
derivatives somewhere inside. A strict height gap on a ball forces an open ball of slopes,
with each slope realized by an affine majorant touching the function in the interior.
-/

public section

open Metric Set Filter
open scoped Topology

namespace BoundaryRolle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {f g : E → ℝ}

omit [NormedSpace ℝ E] in
private theorem interior_max (hK : IsCompact K) (hc : ContinuousOn f K) {a : E} (ha : a ∈ K)
    (hb : ∀ y ∈ frontier K, f y < f a) : ∃ p ∈ interior K, IsMaxOn f K p := by
  obtain ⟨p, hp, hm⟩ := hK.exists_isMaxOn ⟨a, ha⟩ hc
  exact ⟨p, (mem_interior_iff_notMem_frontier hp).mpr (fun hh => (hb p hh).not_ge (hm ha)), hm⟩

/-- **Interior contact with an affine majorant of prescribed slope.**
Let $K$ be a compact subset of a real normed space and let $f$ be continuous on $K$ and
Fréchet differentiable in its interior. Let $L$ be a continuous linear functional. If some
$a\in K$ satisfies $f(y)-L(y)<f(a)-L(a)$ on the entire boundary, there is an interior point
$p$ with $Df(p)=L$ and $f(x)\le f(p)+L(x-p)$ for every $x\in K$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.10, p. 45, poses a zero-slope problem on the unit circle; the compact-set contact statement
with prescribed slope is derived here. -/
theorem exists_affine_contact (hK : IsCompact K) (hc : ContinuousOn f K)
    (hd : DifferentiableOn ℝ f (interior K)) (L : E →L[ℝ] ℝ) {a : E} (ha : a ∈ K)
    (hb : ∀ y ∈ frontier K, f y - L y < f a - L a) :
    ∃ p ∈ interior K, HasFDerivAt f L p ∧ ∀ x ∈ K, f x ≤ f p + L (x - p) := by
  obtain ⟨p, hp, hm⟩ := interior_max (f := fun x => f x - L x) hK
    (hc.sub L.continuous.continuousOn) ha hb
  have hD := ((hd p hp).differentiableAt (isOpen_interior.mem_nhds hp)).hasFDerivAt
  have he := (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hp)).hasFDerivAt_eq_zero
    (hD.sub L.hasFDerivAt)
  refine ⟨p, hp, hD.congr_fderiv (sub_eq_zero.mp he), fun x hx => ?_⟩
  have H : f x - L x ≤ f p - L p := hm hx
  rw [map_sub]; linarith

/-- **Rolle's theorem for common boundary values on a compact set.**
Let $K$ be compact with nonempty interior in a real normed space. Two real-valued functions
continuous on $K$ and Fréchet differentiable on its interior that agree on its boundary have
the same Fréchet derivative at some interior point. No connectedness or smoothness of the
boundary is required.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.3, Exercise 8.3.10, p. 45, for a differentiable function vanishing on the unit circle and
its two coordinate partial derivatives. The common-boundary and compact-set version, including
the interior location, is derived here. -/
theorem exists_matching_derivatives (hK : IsCompact K) (hI : (interior K).Nonempty)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) (df : DifferentiableOn ℝ f (interior K))
    (dg : DifferentiableOn ℝ g (interior K)) (hb : EqOn f g (frontier K)) :
    ∃ p ∈ interior K, fderiv ℝ f p = fderiv ℝ g p := by
  have above {u v : E → ℝ} (hu : ContinuousOn u K) (hv : ContinuousOn v K)
      (du : DifferentiableOn ℝ u (interior K)) (dv : DifferentiableOn ℝ v (interior K))
      (he : EqOn u v (frontier K)) {a : E} (ha : a ∈ K) (hlt : v a < u a) :
      ∃ p ∈ interior K, fderiv ℝ u p = fderiv ℝ v p := by
    obtain ⟨p, hp, hm⟩ := interior_max hK (hu.sub hv) ha (fun y hy => by
      change u y - v y < u a - v a; rw [he hy, sub_self]; exact sub_pos.mpr hlt)
    have h₁ := ((du p hp).differentiableAt (isOpen_interior.mem_nhds hp)).hasFDerivAt
    have h₂ := ((dv p hp).differentiableAt (isOpen_interior.mem_nhds hp)).hasFDerivAt
    exact ⟨p, hp, sub_eq_zero.mp ((hm.isLocalMax (mem_interior_iff_mem_nhds.mp hp)
      ).hasFDerivAt_eq_zero (h₁.sub h₂))⟩
  by_cases he : EqOn f g K
  · obtain ⟨p, hp⟩ := hI
    have h : f =ᶠ[𝓝 p] g := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hp] with y hy using he hy
    exact ⟨p, hp, h.fderiv_eq⟩
  · obtain ⟨a, ha, hne⟩ : ∃ a ∈ K, f a ≠ g a := by simpa [EqOn] using he
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨p, hp, heq⟩ := above hg hf dg df hb.symm ha hlt
      exact ⟨p, hp, heq.symm⟩
    · exact above hf hg df dg hb ha hgt

/-- **A boundary height gap forces an open ball of derivatives.**
Suppose $f$ is real-valued, continuous on the closed ball of radius $R>0$ centered at $a$ in a
proper real normed space, and Fréchet differentiable on the open ball. Suppose $f(y)\le m$ on
the boundary sphere. For every continuous linear functional $L$ with $R\|L\|<f(a)-m$, there
is $p$ in the open ball with $Df(p)=L$, and $f(x)\le f(p)+L(x-p)$ on the whole closed ball.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.10, p. 45, asks for a critical point from circular boundary data. The quantitative
radius and simultaneous affine majorant are derived here. -/
theorem ball_of_slopes [ProperSpace E] {a : E} {R m : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall a R)) (hd : DifferentiableOn ℝ f (ball a R))
    (hb : ∀ y ∈ sphere a R, f y ≤ m) (L : E →L[ℝ] ℝ) (hL : R * ‖L‖ < f a - m) :
    ∃ p ∈ ball a R, HasFDerivAt f L p ∧ ∀ x ∈ closedBall a R, f x ≤ f p + L (x - p) := by
  rw [← interior_closedBall a hR.ne'] at hd ⊢
  apply exists_affine_contact (isCompact_closedBall a R) hf hd L (mem_closedBall_self hR.le)
  intro y hy
  have hs := frontier_closedBall_subset_sphere hy
  have hnorm : ‖a - y‖ = R := by rw [← dist_eq_norm, dist_comm]; exact hs
  have H := L.le_opNorm (a - y)
  rw [map_sub, hnorm, Real.norm_eq_abs] at H
  linarith [hb y hs, le_abs_self (L a - L y), mul_comm R ‖L‖]

end BoundaryRolle
