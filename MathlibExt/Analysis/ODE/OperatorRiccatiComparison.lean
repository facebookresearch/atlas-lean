/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Comparison theorem for operator Riccati equations

Let `E` be a finite-dimensional real inner product space. Self-adjoint operators on `E` are
ordered by the Loewner order: `A ≤ B` when `B - A` is positive. This file proves the comparison
theorem for two Riccati equations `H' + H² + S = 0` and `H₂' + H₂² + S₂ = 0` on an interval
`(a, b]`: if `S` and `S₂` are continuous on the closed interval `[a, b]`, `S ≤ S₂` on `(a, b]`,
and the difference `H₂ - H` tends to an operator `L ≤ 0` at `a`, then `H₂ ≤ H` on `(a, b]`. The
continuity at `a` cannot be dropped: in dimension one, `H t = -1/t` and `H₂ t = -1/t + t` solve
such equations on `(0, 1]` with `S t = -2/t²` and `S₂ t = -2/t² + 1 - t²`, so `S ≤ S₂` and
`H₂ - H → 0`, yet `H₂ > H`. It also proves the strict form: at a time `t₁` where `S₂ t₁ - S t₁` is
positive definite, `⟪H₂ t₁ x, x⟫ < ⟪H t₁ x, x⟫` for every nonzero `x`. Via an orthonormal basis,
self-adjoint operators on `E` correspond to symmetric matrices and the Loewner order to that of
symmetric matrices.

The proof rescales the quadratic form of `A = H₂ - H` by an exponential factor and maximises it
over `[a, b]` times the unit sphere: at a positive maximum the maximising unit vector is an
eigenvector of `A`, and the Riccati equations then force the time derivative there to be
negative, which is impossible at a maximum approached from the left. The needed upper bound on
`-(H + H₂)` on all of `(a, b]` comes from the Riccati equations together with a bound on `S + S₂`
over `[a, b]`, which is where the continuity of `S` and `S₂` on the closed interval is used.

## Main results

* `ContinuousLinearMap.riccati_comparison`: the comparison theorem.
* `ContinuousLinearMap.riccati_comparison_strict`: the strict comparison at a time where
  `S₂ - S` is positive definite.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Theorem 11.6, stated here for
  self-adjoint operators on a finite-dimensional real inner product space and assuming only that
  `H` and `H₂` are differentiable within `(a, b]` (not smooth). The strict form at a time where
  `S₂ - S` is positive definite is an addition, proved by the same method.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function with a derivative from the left at `t` that is maximal at `t` among nearby times on
the left has a nonnegative derivative there. -/
private theorem nonneg_of_hasDerivWithinAt_Ioo_of_le {f : ℝ → ℝ} {f' a t : ℝ} (hat : a < t)
    (hf : HasDerivWithinAt f f' (Ioo a t) t) (hle : ∀ s ∈ Ioo a t, f s ≤ f t) : 0 ≤ f' := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Ioo a t ↦ lt_irrefl t h.2),
    nhdsWithin_Ioo_eq_nhdsLT hat] at hf
  refine ge_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (hle s hs)) (sub_nonpos.2 hs.2.le)

omit [FiniteDimensional ℝ E] in
/-- The quadratic form of a differentiable operator-valued function is differentiable. -/
private theorem hasDerivWithinAt_inner_apply {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} {s : Set ℝ}
    {t : ℝ} (h : HasDerivWithinAt A A' s t) (x : E) :
    HasDerivWithinAt (fun r ↦ ⟪A r x, x⟫) ⟪A' x, x⟫ s t := by
  have h1 := h.clm_apply (hasDerivWithinAt_const t s x)
  simpa using h1.inner ℝ (hasDerivWithinAt_const t s x)

/-- For a self-adjoint `T`, the quadratic form of `T²` at `x` is `‖T x‖²`. -/
private theorem inner_mul_self_apply {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) (x : E) :
    ⟪(T * T) x, x⟫ = ‖T x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact hT.isSymmetric (T x) x

omit [FiniteDimensional ℝ E] in
/-- `S ≤ S₂` in the Loewner order gives `⟪S x, x⟫ ≤ ⟪S₂ x, x⟫`. -/
private theorem inner_le_inner_of_le {S S' : E →L[ℝ] E} (h : S ≤ S') (x : E) :
    ⟪S x, x⟫ ≤ ⟪S' x, x⟫ := by
  have := ((ContinuousLinearMap.le_def).1 h).re_inner_nonneg_left x
  simp only [sub_apply, inner_sub_left, RCLike.re_to_real] at this
  linarith

namespace ContinuousLinearMap

/-- **Comparison theorem for operator Riccati equations.** Let `E` be a finite-dimensional real
inner product space, `a, b` real numbers, and `H, H₂, S, S₂ : ℝ → (E →L[ℝ] E)`. Suppose that on
`(a, b]` the operators `H t` and `H₂ t` are self-adjoint and satisfy the Riccati equations
`H' = -H² - S` and `H₂' = -H₂² - S₂` (derivatives within `(a, b]`, so one-sided at `b`), that `S`
and `S₂` are continuous on `[a, b]` with `S t ≤ S₂ t` for `t ∈ (a, b]` in the Loewner order, and
that `H₂ t - H t` tends to an operator `L ≤ 0` as `t` tends to `a` from the right. Then
`H₂ t ≤ H t` for every `t ∈ (a, b]`. -/
theorem riccati_comparison {H H₂ S S₂ : ℝ → E →L[ℝ] E} {a b : ℝ} {L : E →L[ℝ] E}
    (hHsa : ∀ t ∈ Ioc a b, IsSelfAdjoint (H t)) (hH₂sa : ∀ t ∈ Ioc a b, IsSelfAdjoint (H₂ t))
    (hH : ∀ t ∈ Ioc a b, HasDerivWithinAt H (-(H t * H t) - S t) (Ioc a b) t)
    (hH₂ : ∀ t ∈ Ioc a b, HasDerivWithinAt H₂ (-(H₂ t * H₂ t) - S₂ t) (Ioc a b) t)
    (hS : ContinuousOn S (Icc a b)) (hS₂ : ContinuousOn S₂ (Icc a b))
    (hSS₂ : ∀ t ∈ Ioc a b, S t ≤ S₂ t)
    (hlim : Tendsto (fun t ↦ H₂ t - H t) (𝓝[>] a) (𝓝 L)) (hL : L ≤ 0) :
    ∀ t ∈ Ioc a b, H₂ t ≤ H t := by
  -- It suffices to bound the quadratic form of `H₂ - H`.
  suffices key : ∀ t ∈ Ioc a b, ∀ x, ⟪(H₂ t - H t) x, x⟫ ≤ 0 by
    intro t ht
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(hHsa t ht).sub (hH₂sa t ht), fun x ↦ ?_⟩
    have := key t ht x
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      inner_sub_left, RCLike.re_to_real] at this ⊢
    linarith
  -- A lower bound for `⟪H x, x⟫ + ⟪H₂ x, x⟫` on `(a, b]`.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hS.add hS₂)
  set K : ℝ := ‖H b‖ + ‖H₂ b‖ + |C| * (b - a) with hK
  have hp : ∀ s ∈ Ioc a b, ∀ x, -(K * ‖x‖ ^ 2) ≤ ⟪H s x, x⟫ + ⟪H₂ s x, x⟫ := by
    intro s hs x
    have hb : b ∈ Ioc a b := ⟨hs.1.trans_le hs.2, le_rfl⟩
    set c₀ : ℝ := |C| * ‖x‖ ^ 2
    let φ : ℝ → ℝ := fun r ↦ ⟪H r x, x⟫ + ⟪H₂ r x, x⟫ - c₀ * r
    have hφ : ∀ r ∈ Ioc a b, HasDerivWithinAt φ
        (⟪(-(H r * H r) - S r) x, x⟫ + ⟪(-(H₂ r * H₂ r) - S₂ r) x, x⟫ - c₀ * 1) (Ioc a b) r :=
      fun r hr ↦ ((hasDerivWithinAt_inner_apply (hH r hr) x).add
        (hasDerivWithinAt_inner_apply (hH₂ r hr) x)).sub ((hasDerivWithinAt_id r _).const_mul c₀)
    have hanti : AntitoneOn φ (Ioc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc a b)
        (f' := fun r ↦ ⟪(-(H r * H r) - S r) x, x⟫ + ⟪(-(H₂ r * H₂ r) - S₂ r) x, x⟫ - c₀ * 1)
        (fun r hr ↦ (hφ r hr).continuousWithinAt) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · rw [interior_Ioc] at hr ⊢
        exact (hφ r (Ioo_subset_Ioc_self hr)).mono Ioo_subset_Ioc_self
      · rw [interior_Ioc] at hr
        have hr' := Ioo_subset_Ioc_self hr
        have hbound : -⟪(S r + S₂ r) x, x⟫ ≤ C * ‖x‖ ^ 2 := by
          have h1 := abs_real_inner_le_norm ((S r + S₂ r) x) x
          have h2 := (S r + S₂ r).le_opNorm x
          have h3 := hC r (Ioc_subset_Icc_self hr')
          have h4 : ‖(S r + S₂ r) x‖ * ‖x‖ ≤ C * ‖x‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg x)))
              (norm_nonneg x)
          nlinarith [neg_abs_le ⟪(S r + S₂ r) x, x⟫]
        simp only [sub_apply, neg_apply, inner_sub_left,
          inner_neg_left, inner_mul_self_apply (hHsa r hr'), inner_mul_self_apply (hH₂sa r hr'),
          add_apply, inner_add_left, mul_one] at hbound ⊢
        nlinarith [le_abs_self C, sq_nonneg ‖x‖, sq_nonneg ‖H r x‖, sq_nonneg ‖H₂ r x‖]
    have hsb := hanti hs hb hs.2
    have hHb : -(‖H b‖ * ‖x‖ ^ 2) ≤ ⟪H b x, x⟫ := by
      have h1 := abs_real_inner_le_norm (H b x) x
      have h2 := (H b).le_opNorm x
      nlinarith [neg_abs_le ⟪H b x, x⟫, norm_nonneg x]
    have hH₂b : -(‖H₂ b‖ * ‖x‖ ^ 2) ≤ ⟪H₂ b x, x⟫ := by
      have h1 := abs_real_inner_le_norm (H₂ b x) x
      have h2 := (H₂ b).le_opNorm x
      nlinarith [neg_abs_le ⟪H₂ b x, x⟫, norm_nonneg x]
    have hc₀ : 0 ≤ c₀ := by positivity
    simp only [φ] at hsb
    nlinarith [hs.1, hs.2]
  -- The continuous extension of `H₂ - H` to `[a, b]`.
  set A : ℝ → E →L[ℝ] E := Function.update (fun t ↦ H₂ t - H t) a L with hA
  have hAeq : ∀ t ∈ Ioc a b, A t = H₂ t - H t := fun t ht ↦ Function.update_of_ne ht.1.ne' _ _
  have hAc : ContinuousOn A (Icc a b) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · refine continuousWithinAt_update_same.2 (hlim.mono_left (nhdsWithin_mono _ ?_))
      exact fun y hy ↦ lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)
    · have hs' : s ∈ Ioc a b := ⟨has, hs.2⟩
      have hcont : ContinuousWithinAt (fun t ↦ H₂ t - H t) (Ioc a b) s :=
        ((hH₂ s hs').sub (hH s hs')).continuousWithinAt
      have hmem : Ioc a b ∈ 𝓝[Icc a b] s :=
        mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Ioi_mem_nhds has))
          fun y hy ↦ ⟨hy.2, hy.1.2⟩
      refine (hcont.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ (hAeq s hs')
      filter_upwards [hmem] with y hy using hAeq y hy
  -- The rescaled quadratic form on `[a, b] × sphere`.
  set c : ℝ := K + 1
  let F : ℝ × E → ℝ := fun z ↦ Real.exp (-c * z.1) * ⟪A z.1 z.2, z.2⟫
  have hF : ∀ s ∈ Icc a b, ∀ y ∈ Metric.sphere (0 : E) 1, F (s, y) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, y, hy, hpos⟩ := hcon
    have hFc : ContinuousOn F (Icc a b ×ˢ Metric.sphere (0 : E) 1) := by
      refine ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
        ?_
      exact ((hAc.comp continuousOn_fst
        fun z (hz : z ∈ Icc a b ×ˢ Metric.sphere (0 : E) 1) ↦ hz.1).clm_apply
          continuousOn_snd).inner continuousOn_snd
    obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, hx₀⟩, hmax⟩ :=
      (isCompact_Icc.prod (isCompact_sphere 0 1)).exists_isMaxOn ⟨(s, y), hs, hy⟩ hFc
    have hmax' : ∀ z ∈ Icc a b ×ˢ Metric.sphere (0 : E) 1, F z ≤ F (t₀, x₀) :=
      fun z hz ↦ hmax hz
    have hx₀n : ‖x₀‖ = 1 := by simpa using hx₀
    have hF₀ : 0 < F (t₀, x₀) := hpos.trans_le (hmax' (s, y) ⟨hs, hy⟩)
    -- The maximum is not attained at `a`.
    have ht₀a : t₀ ≠ a := by
      rintro rfl
      have hLx : ⟪L x₀, x₀⟫ ≤ 0 := by
        have := inner_le_inner_of_le hL x₀
        simpa using this
      have : F (t₀, x₀) ≤ 0 := by
        simp only [F, A, Function.update_self]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hLx
      linarith
    have ht₀' : t₀ ∈ Ioc a b := ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ht₀a), ht₀.2⟩
    set lam : ℝ := ⟪(H₂ t₀ - H t₀) x₀, x₀⟫
    have hFt₀ : F (t₀, x₀) = Real.exp (-c * t₀) * lam := by
      simp only [F, hAeq t₀ ht₀', lam]
    have hlam : 0 < lam := by
      rw [hFt₀] at hF₀
      exact pos_of_mul_pos_right hF₀ (Real.exp_pos _).le
    -- The maximising unit vector is an eigenvector of `H₂ t₀ - H t₀`.
    have hmaxOn : IsMaxOn (H₂ t₀ - H t₀).reApplyInnerSelf (Metric.sphere (0 : E) ‖x₀‖) x₀ := by
      intro y' hy'
      rw [hx₀n] at hy'
      have h1 := hmax' (t₀, y') ⟨ht₀, hy'⟩
      simp only [F, hAeq t₀ ht₀'] at h1
      simp only [mem_ofPred_eq, ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
      exact le_of_mul_le_mul_left h1 (Real.exp_pos _)
    have heig := ((hH₂sa t₀ ht₀').sub (hHsa t₀ ht₀')).eq_smul_self_of_isLocalExtrOn_real
      (Or.inr hmaxOn.isLocalMaxOn)
    set r := (H₂ t₀ - H t₀).rayleighQuotient x₀
    have hr : r = lam := by
      simp only [lam, heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hx₀n]
      ring
    have hH₂x₀ : H₂ t₀ x₀ = H t₀ x₀ + lam • x₀ := by
      rw [← hr, ← heig, sub_apply]
      abel
    -- The derivative of the rescaled quadratic form at `t₀` is negative.
    set A' : E →L[ℝ] E := (-(H₂ t₀ * H₂ t₀) - S₂ t₀) - (-(H t₀ * H t₀) - S t₀)
    have hq := hasDerivWithinAt_inner_apply ((hH₂ t₀ ht₀').sub (hH t₀ ht₀')) x₀
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-c * r)) (Real.exp (-c * t₀) * (-c * 1))
        (Ioc a b) t₀ := ((hasDerivWithinAt_id t₀ _).const_mul (-c)).exp
    have hh := hexp.mul hq
    have hA'x₀ : ⟪A' x₀, x₀⟫ ≤ lam * K := by
      have hSS := inner_le_inner_of_le (hSS₂ t₀ ht₀') x₀
      have hpx := hp t₀ ht₀' x₀
      have hn : ‖H₂ t₀ x₀‖ ^ 2 = ‖H t₀ x₀‖ ^ 2 + 2 * lam * ⟪H t₀ x₀, x₀⟫ + lam ^ 2 := by
        rw [hH₂x₀, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hx₀n,
          mul_one, sq_abs]
        ring
      have hi : ⟪H₂ t₀ x₀, x₀⟫ = ⟪H t₀ x₀, x₀⟫ + lam := by
        rw [hH₂x₀, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx₀n]
        ring
      simp only [A', sub_apply, neg_apply, inner_sub_left, inner_neg_left, hx₀n] at hpx ⊢
      rw [inner_mul_self_apply (hHsa t₀ ht₀'), inner_mul_self_apply (hH₂sa t₀ ht₀'), hn]
      rw [hi] at hpx
      nlinarith
    have hneg : Real.exp (-c * t₀) * (-c * 1) * lam + Real.exp (-c * t₀) * ⟪A' x₀, x₀⟫ < 0 := by
      have he := Real.exp_pos (-c * t₀)
      have : Real.exp (-c * t₀) * (-c * lam + ⟪A' x₀, x₀⟫) < 0 :=
        mul_neg_of_pos_of_neg he (by simp only [c]; nlinarith)
      linarith
    -- But `t₀` is a maximum approached from the left.
    have hsub : Ioo a t₀ ⊆ Ioc a b := fun z hz ↦ ⟨hz.1, hz.2.le.trans ht₀'.2⟩
    have hnonneg := nonneg_of_hasDerivWithinAt_Ioo_of_le ht₀'.1 (hh.mono hsub) fun s' hs' ↦ by
        have hs'' : s' ∈ Ioc a b := ⟨hs'.1, hs'.2.le.trans ht₀'.2⟩
        have h1 := hmax' (s', x₀) ⟨Ioc_subset_Icc_self hs'', hx₀⟩
        simp only [F, hAeq s' hs'', hAeq t₀ ht₀'] at h1
        exact h1
    simp only [Pi.sub_apply] at hnonneg
    exact absurd hnonneg (not_le.2 hneg)
  -- From unit vectors to all vectors.
  intro t ht x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hx]
  have h1 := hF t (Ioc_subset_Icc_self ht) _ hu
  simp only [F, hAeq t ht] at h1
  have h2 : ⟪(H₂ t - H t) (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫ ≤ 0 :=
    nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h2
  have hxpos : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  nlinarith [mul_pos hxpos hxpos]

/-- **Strict comparison theorem for operator Riccati equations.** Let `E` be a finite-dimensional
real inner product space, `a, b` real numbers, and `H, H₂, S, S₂ : ℝ → (E →L[ℝ] E)`. Suppose, as in
`ContinuousLinearMap.riccati_comparison`, that on `(a, b]` the operators `H t` and `H₂ t` are
self-adjoint and satisfy `H' = -H² - S` and `H₂' = -H₂² - S₂` (derivatives within `(a, b]`), that
`S` and `S₂` are continuous on `[a, b]` with `S t ≤ S₂ t` for `t ∈ (a, b]`, and that `H₂ t - H t`
tends to an operator `L ≤ 0` as `t` tends to `a` from the right. If `t₁ ∈ (a, b]` and
`S₂ t₁ - S t₁` is positive definite (`0 < ⟪(S₂ t₁ - S t₁) x, x⟫` for every `x ≠ 0`), then
`⟪H₂ t₁ x, x⟫ < ⟪H t₁ x, x⟫` for every `x ≠ 0`. -/
theorem riccati_comparison_strict {H H₂ S S₂ : ℝ → E →L[ℝ] E} {a b : ℝ} {L : E →L[ℝ] E}
    (hHsa : ∀ t ∈ Ioc a b, IsSelfAdjoint (H t)) (hH₂sa : ∀ t ∈ Ioc a b, IsSelfAdjoint (H₂ t))
    (hH : ∀ t ∈ Ioc a b, HasDerivWithinAt H (-(H t * H t) - S t) (Ioc a b) t)
    (hH₂ : ∀ t ∈ Ioc a b, HasDerivWithinAt H₂ (-(H₂ t * H₂ t) - S₂ t) (Ioc a b) t)
    (hS : ContinuousOn S (Icc a b)) (hS₂ : ContinuousOn S₂ (Icc a b))
    (hSS₂ : ∀ t ∈ Ioc a b, S t ≤ S₂ t)
    (hlim : Tendsto (fun t ↦ H₂ t - H t) (𝓝[>] a) (𝓝 L)) (hL : L ≤ 0)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioc a b) (hpos : ∀ x ≠ 0, 0 < ⟪(S₂ t₁ - S t₁) x, x⟫) :
    ∀ x ≠ 0, ⟪H₂ t₁ x, x⟫ < ⟪H t₁ x, x⟫ := by
  have hle := riccati_comparison hHsa hH₂sa hH hH₂ hS hS₂ hSS₂ hlim hL
  have hq : ∀ t ∈ Ioc a b, ∀ x, ⟪(H₂ t - H t) x, x⟫ ≤ 0 := fun t ht x ↦ by
    have := inner_le_inner_of_le (hle t ht) x
    simp only [sub_apply, inner_sub_left]
    linarith
  intro x hx
  by_contra hcon
  push Not at hcon
  have h0 : ⟪(H₂ t₁ - H t₁) x, x⟫ = 0 := by
    have := hq t₁ ht₁ x
    simp only [sub_apply, inner_sub_left] at this ⊢
    linarith
  -- `x` maximises the quadratic form of `H₂ t₁ - H t₁`, so it lies in its kernel.
  have hmaxOn : IsMaxOn (H₂ t₁ - H t₁).reApplyInnerSelf (Metric.sphere 0 ‖x‖) x := by
    intro y _
    simp only [mem_ofPred_eq, ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, h0]
    exact hq t₁ ht₁ y
  have heig := ((hH₂sa t₁ ht₁).sub (hHsa t₁ ht₁)).eq_smul_self_of_isLocalExtrOn_real
    (Or.inr hmaxOn.isLocalMaxOn)
  have hr : (H₂ t₁ - H t₁).rayleighQuotient x = 0 := by
    have h1 := congrArg (fun v ↦ ⟪v, x⟫) heig
    simp only [h0, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have hx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1.symm).resolve_right hx2
  have hAx : H₂ t₁ x = H t₁ x := by
    have h1 := heig
    rw [hr, zero_smul, sub_apply, sub_eq_zero] at h1
    exact h1
  -- The time derivative of the quadratic form at `t₁` is negative, but `t₁` is a maximum from
  -- the left.
  have hd := hasDerivWithinAt_inner_apply ((hH₂ t₁ ht₁).sub (hH t₁ ht₁)) x
  have hsub : Ioo a t₁ ⊆ Ioc a b := fun z hz ↦ ⟨hz.1, hz.2.le.trans ht₁.2⟩
  have hnonneg := nonneg_of_hasDerivWithinAt_Ioo_of_le ht₁.1 (hd.mono hsub) fun s hs ↦ by
    simp only [Pi.sub_apply]
    rw [h0]
    exact hq s (hsub hs) x
  have hval : ⟪(-(H₂ t₁ * H₂ t₁) - S₂ t₁ - (-(H t₁ * H t₁) - S t₁)) x, x⟫ =
      -⟪(S₂ t₁ - S t₁) x, x⟫ := by
    simp only [sub_apply, neg_apply, inner_sub_left, inner_neg_left]
    rw [inner_mul_self_apply (hHsa t₁ ht₁), inner_mul_self_apply (hH₂sa t₁ ht₁), hAx]
    ring
  have := hpos x hx
  linarith

end ContinuousLinearMap
