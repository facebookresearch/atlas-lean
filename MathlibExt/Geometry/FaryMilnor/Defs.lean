/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.ArgumentPrincipleSteps
public import MathlibExt.Geometry.FaryMilnorShared

/-!
# Definitions for the proof of the Fáry–Milnor theorem

The objects that the steps of the proof of the Fáry–Milnor theorem share.

* `FaryMilnor.height r v t = ⟪v, r t⟫` is the height of a space curve `r` in the direction `v`,
  and `FaryMilnor.maxCount r v` the number of strict local maxima of that height in one period
  `[0, 2π)`.
* `FaryMilnor.IsC1KnotIsotopy H` says that `t ↦ H t s`, for `s ∈ [0, 1]`, is a continuous family
  of `C¹`, regular, `2π`-periodic curves, injective on `[0, 2π)`, whose velocity depends
  continuously on `(t, s)`; `FaryMilnor.C1Isotopic r₀ r₁` says that such a family joins `r₀` to
  `r₁`.
* `FaryMilnor.IsMorseUnimodal r e t₁ t₂` says that `r` is a smooth knot-like curve whose height in
  the unit direction `e` increases strictly on `(t₁, t₂)` and decreases strictly on
  `(t₂, t₁ + 2π)`, with nondegenerate minimum at `t₁` and maximum at `t₂`.
* `FaryMilnor.IsHeightNormalForm ρ e` says that `ρ` is such a curve whose height in the unit
  direction `e` is exactly `-cos θ`.
* `FaryMilnor.sphereMeasure` is the surface measure on the unit sphere of `ℝ³`.

It also collects basic facts that several steps use: the period `2π` is positive, the height of
a smooth knot is real-analytic and `2π`-periodic with derivative `⟪v, r'⟫`, and any two vectors of
`ℝ³` have a common orthogonal unit vector.

## References

* J. Milnor, *On the total curvature of knots*, Ann. of Math. (2) 52 (1950) 248–257.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

/-- **Height of a space curve in a direction.** For a curve $r \colon \mathbb{R} \to \mathbb{R}^3$,
a vector $v \in \mathbb{R}^3$ and $t \in \mathbb{R}$, the height of $r$ in the direction $v$ at
time $t$ is the inner product $\langle v, r(t) \rangle$. -/
def height (r : ℝ → Space) (v : Space) (t : ℝ) : ℝ :=
  inner ℝ v (r t)

/-- **Strict local maximum.** A real function $f$ has a strict local maximum at $t$ when
$f(s) < f(t)$ for every $s \ne t$ close enough to $t$. -/
def IsStrictLocalMaxAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[≠] t, f s < f t

/-- **Number of maxima of a height function.** For a curve $r \colon \mathbb{R} \to \mathbb{R}^3$
and a vector $v$, the number (possibly infinite) of times $t \in [0, 2\pi)$ at which the height
$s \mapsto \langle v, r(s) \rangle$ has a strict local maximum. -/
def maxCount (r : ℝ → Space) (v : Space) : ℕ∞ :=
  {t ∈ Ico (0 : ℝ) period | IsStrictLocalMaxAt (height r v) t}.encard

/-- **Surface measure on the unit sphere.** The measure on the unit sphere of $\mathbb{R}^3$
induced by Lebesgue measure through cones over the origin; its total mass is $4\pi$. -/
abbrev sphereMeasure : Measure (Metric.sphere (0 : Space) 1) :=
  (volume : Measure Space).toSphere

/-- **Isotopy of closed space curves of class $C^1$.** A map
$H \colon \mathbb{R} \to \mathbb{R} \to \mathbb{R}^3$ is an isotopy of closed curves of class $C^1$
when, for every $s \in [0, 1]$, the curve $t \mapsto H(t, s)$ is continuously differentiable,
$2\pi$-periodic, regular and injective on $[0, 2\pi)$, and both $(t, s) \mapsto H(t, s)$ and
$(t, s) \mapsto \partial_t H(t, s)$ are continuous on $\mathbb{R} \times [0, 1]$. -/
structure IsC1KnotIsotopy (H : ℝ → ℝ → Space) : Prop where
  contDiff : ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ 1 (fun t => H t s)
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (univ ×ˢ Icc 0 1)
  continuousOn_deriv :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => H t p.2) p.1) (univ ×ˢ Icc 0 1)
  periodic : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (fun t => H t s) period
  regular : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, deriv (fun t => H t s) t ≠ 0
  injOn : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t => H t s) (Ico 0 period)

/-- **Closed curves isotopic through curves of class $C^1$.** Two curves
$r_0, r_1 \colon \mathbb{R} \to \mathbb{R}^3$ are isotopic through closed curves of class $C^1$ when
an isotopy of closed curves of class $C^1$ $H$ has $H(t, 0) = r_0(t)$ and $H(t, 1) = r_1(t)$ for
every $t$. -/
def C1Isotopic (r₀ r₁ : ℝ → Space) : Prop :=
  ∃ H : ℝ → ℝ → Space, IsC1KnotIsotopy H ∧ (∀ t, H t 0 = r₀ t) ∧ ∀ t, H t 1 = r₁ t

/-- **Morse unimodal closed curve.** A curve $r \colon \mathbb{R} \to \mathbb{R}^3$ is Morse
unimodal in the unit direction $e$ with minimum time $t_1$ and maximum time $t_2$ when it is
smooth, $2\pi$-periodic, regular and injective on $[0, 2\pi)$, $t_1 < t_2 < t_1 + 2\pi$, the
derivative of its height $h = \langle e, r \rangle$ is positive on $(t_1, t_2)$ and negative on
$(t_2, t_1 + 2\pi)$, $h''(t_1) > 0$ and $h''(t_2) < 0$. -/
structure IsMorseUnimodal (r : ℝ → Space) (e : Space) (t₁ t₂ : ℝ) : Prop where
  norm_eq_one : ‖e‖ = 1
  smooth : ContDiff ℝ ∞ r
  periodic : Function.Periodic r period
  regular : ∀ t, deriv r t ≠ 0
  injOn : InjOn r (Ico 0 period)
  lt : t₁ < t₂
  lt_add : t₂ < t₁ + period
  deriv_pos : ∀ t ∈ Ioo t₁ t₂, 0 < deriv (height r e) t
  deriv_neg : ∀ t ∈ Ioo t₂ (t₁ + period), deriv (height r e) t < 0
  deriv2_min : 0 < deriv (deriv (height r e)) t₁
  deriv2_max : deriv (deriv (height r e)) t₂ < 0

/-- **Height normal form of a closed curve.** A curve $\rho \colon \mathbb{R} \to \mathbb{R}^3$ is
in height normal form for the unit direction $e$ when it is of class $C^2$, $2\pi$-periodic,
regular and injective on $[0, 2\pi)$, and its height is $\langle e, \rho(\theta) \rangle =
-\cos \theta$ for every $\theta$. -/
structure IsHeightNormalForm (ρ : ℝ → Space) (e : Space) : Prop where
  norm_eq_one : ‖e‖ = 1
  contDiff : ContDiff ℝ 2 ρ
  periodic : Function.Periodic ρ period
  regular : ∀ θ, deriv ρ θ ≠ 0
  injOn : InjOn ρ (Ico 0 period)
  height_eq : ∀ θ, height ρ e θ = -Real.cos θ

/-! ### Basic facts shared by the steps of the proof -/

/-- **Positivity of the period.** The period $2\pi$ of a parametrised knot is positive. -/
theorem period_pos : 0 < period := by
  unfold period; positivity

/-- **Points of one period.** If $x, y \in [0, 2\pi)$ and $y = x + 2\pi k$ for an integer $k$,
then $y = x$. -/
theorem eq_of_mem_Ico_of_eq_add {x y : ℝ} (hx : x ∈ Ico 0 period) (hy : y ∈ Ico 0 period)
    (k : ℤ) (h : y = x + k * period) : y = x := by
  have e1 : toIcoMod period_pos 0 y = y := (toIcoMod_eq_self period_pos).2 (by simpa using hy)
  have e2 : toIcoMod period_pos 0 x = x := (toIcoMod_eq_self period_pos).2 (by simpa using hx)
  rw [← e1, ← e2, h, ← zsmul_eq_mul, toIcoMod_add_zsmul]

/-- **Common orthogonal unit vector.** For any two vectors $a, c \in \mathbb{R}^3$ there is a
unit vector $B$ with $\langle B, a \rangle = \langle B, c \rangle = 0$. -/
theorem exists_unit_orthogonal (a c : Space) :
    ∃ B : Space, ‖B‖ = 1 ∧ inner ℝ B a = 0 ∧ inner ℝ B c = 0 := by
  set K := Submodule.span ℝ (Set.range ![a, c]) with hK
  have hKle : Module.finrank ℝ K ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) (b := ![a, c])
    rw [Fintype.card_fin] at this
    exact this
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin] at hsum
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have ha : inner ℝ a x = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))) hx
  have hc : inner ℝ c x = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))) hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  · rw [real_inner_smul_left, real_inner_comm, ha, mul_zero]
  · rw [real_inner_smul_left, real_inner_comm, hc, mul_zero]

variable {r : ℝ → Space}

/-- **Analyticity of heights.** For a smooth knot $r$ and a vector $v \in \mathbb{R}^3$, the height
$t \mapsto \langle v, r(t) \rangle$ is real-analytic at every point of $\mathbb{R}$. -/
theorem analyticOnNhd_height (hr : IsSmoothKnot r) (v : Space) :
    AnalyticOnNhd ℝ (height r v) univ := by
  have hA : AnalyticOnNhd ℝ r univ := hr.smooth.analyticOnNhd
  intro t _
  have := ((innerSL ℝ v).analyticAt (r t)).comp (hA t (mem_univ t))
  change AnalyticAt ℝ (fun x => inner ℝ v (r x)) t
  simpa [Function.comp_def] using this

/-- **Periodicity of heights.** For a smooth knot $r$ and a vector $v \in \mathbb{R}^3$, the height
$t \mapsto \langle v, r(t) \rangle$ is $2\pi$-periodic. -/
theorem periodic_height (hr : IsSmoothKnot r) (v : Space) :
    Function.Periodic (height r v) period := fun t => by
  simp only [height, hr.periodic t]

/-- **Derivative of a height.** For a smooth knot $r$, a vector $v \in \mathbb{R}^3$ and
$t \in \mathbb{R}$, the height $s \mapsto \langle v, r(s) \rangle$ has derivative
$\langle v, r'(t) \rangle$ at $t$. -/
theorem hasDerivAt_height (hr : IsSmoothKnot r) (v : Space) (t : ℝ) :
    HasDerivAt (height r v) (inner ℝ v (deriv r t)) t :=
  ((innerSL ℝ v).hasFDerivAt (x := r t)).comp_hasDerivAt t
    ((hr.smooth.differentiable (by simp)) t).hasDerivAt

end MathlibExt.Geometry.FaryMilnor
