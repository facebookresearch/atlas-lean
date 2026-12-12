/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Birth.Tilt
public import MathlibExt.Geometry.FaryMilnor.Birth.RotationIndex

/-!
# A third maximum for a planar smooth knot

Let `r` be a smooth knot whose height in a unit direction `B` is constant, so that `r` lies in a
plane orthogonal to `B`, and suppose that every unit direction with a nonconstant height has at
least two strict local maxima of the height in a period. Write the curve in an orthonormal frame
`e₁, e₂` of the plane as `z = ⟪e₁, r⟫ + i ⟪e₂, r⟫` and let `α` be a continuous angle of its
velocity.

* If `α` has a local extremum at `t₀`, the height in the in-plane normal direction at `t₀` (with a
  suitable sign) is antitone near its critical point `t₀`, and a bump is born there by tilting.
* Otherwise `α` is strictly monotone, and by the rotation index theorem it changes by exactly
  `±2π` over a period; then the height in the direction `e₁` has at most one strict local
  maximum in a period, contradicting the assumption.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Real
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor.Birth

variable {r : ℝ → Space}

/-- A strict local maximum is a local maximum. -/
theorem isLocalMax_of_isStrictLocalMaxAt {f : ℝ → ℝ} {t : ℝ} (h : IsStrictLocalMaxAt f t) :
    IsLocalMax f t := by
  unfold IsStrictLocalMaxAt at h
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with s hs
  by_cases hst : s = t
  · rw [hst]
  · exact (hs hst).le

/-- If `f` has derivative `f'` everywhere and `f' ≤ 0` on `(x, y)`, then `f y ≤ f x`. -/
theorem le_of_deriv_nonpos_Ioo {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) {x y : ℝ}
    (hxy : x < y) (hneg : ∀ z ∈ Ioo x y, f' z ≤ 0) : f y ≤ f x := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => hf z)
  have := hneg c hc
  rw [hc', div_le_iff₀ (by linarith)] at this
  linarith

/-- If the height of a smooth knot in the direction `v` is constant, then `⟪v, r'⟫` vanishes. -/
theorem inner_deriv_eq_zero_of_const (hr : IsSmoothKnot r) {v : Space} {t₀ : ℝ}
    (h : ∀ t, height r v t = height r v t₀) (t : ℝ) : inner ℝ v (deriv r t) = 0 := by
  have h1 := hasDerivAt_height hr v t
  rw [show height r v = fun _ => height r v t₀ from funext h] at h1
  exact h1.unique (hasDerivAt_const t _)

/-- A smooth knot has no direction `e` with `⟪e, r'(t)⟫ ≠ 0` for every `t`: the height in such a
direction would be strictly monotone, contradicting periodicity. -/
theorem false_of_inner_deriv_ne_zero (hr : IsSmoothKnot r) {e : Space}
    (he : ∀ t, inner ℝ e (deriv r t) ≠ 0) : False := by
  have hcont : Continuous fun t => inner ℝ e (deriv r t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_inner_deriv hr e t).continuousAt
  have hsign : (∀ t, 0 < inner ℝ e (deriv r t)) ∨ (∀ t, inner ℝ e (deriv r t) < 0) := by
    rcases lt_or_gt_of_ne (he 0) with h0 | h0
    · right; intro t; by_contra h; push Not at h
      obtain ⟨c, hc⟩ := intermediate_value_univ 0 t hcont ⟨h0.le, h⟩
      exact he c hc
    · left; intro t; by_contra h; push Not at h
      obtain ⟨c, hc⟩ := intermediate_value_univ t 0 hcont ⟨h, h0.le⟩
      exact he c hc
  have hp := periodic_height hr e 0
  rw [zero_add] at hp
  rcases hsign with h | h
  · have := lt_of_deriv_pos_Ioo (hasDerivAt_height hr e) period_pos (fun z _ => h z)
    linarith
  · have := lt_of_deriv_neg_Ioo (hasDerivAt_height hr e) period_pos (fun z _ => h z)
    linarith

/-- **Birth at an antitone critical point.** Under the two-maxima hypothesis, if the derivative
`⟪v₀, r'⟫` of the height in a unit direction `v₀` vanishes at `t₀` and is nonpositive on
`(t₀ - η, t₀ + η)`, and the height is not constant, then the height in some nonzero direction has
three bumps in a period. -/
theorem hasThreeBumps_of_antitone (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v)
    {v₀ : Space} (hv₀ : ‖v₀‖ = 1) {t₀ η : ℝ} (hη : 0 < η)
    (hcrit : inner ℝ v₀ (deriv r t₀) = 0)
    (hnonpos : ∀ t, |t - t₀| < η → inner ℝ v₀ (deriv r t) ≤ 0)
    (hnc : ¬ ∀ t, height r v₀ t = height r v₀ t₀) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  have hanti : ∀ x y, |x - t₀| < η → |y - t₀| < η → x < y →
      height r v₀ y ≤ height r v₀ x := by
    intro x y hx hy hxy
    refine le_of_deriv_nonpos_Ioo (hasDerivAt_height hr v₀) hxy fun z hz => hnonpos z ?_
    rw [abs_lt] at hx hy ⊢; constructor <;> linarith [hz.1, hz.2]
  refine hasThreeBumps_of_birth hr h2 hv₀ hcrit ?_ ?_
  · intro hmax
    unfold IsStrictLocalMaxAt at hmax
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
    obtain ⟨ε, hε, hε'⟩ := hmax
    set m := min ε η / 2 with hm
    have e1 := min_le_left ε η
    have e2 := min_le_right ε η
    have hm0 : 0 < m := by positivity
    have h1 := hε' (y := t₀ - m) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (mem_compl_singleton_iff.2 (by linarith : t₀ - m < t₀).ne)
    have h2' := hanti (t₀ - m) t₀ (by rw [abs_lt]; constructor <;> linarith)
      (by simpa using hη) (by linarith)
    linarith
  · by_contra hfr
    rw [not_frequently] at hfr
    apply hnc
    refine eq_of_frequently_eq (analyticAt_height hr v₀) ?_
    have hev : ∀ᶠ s in 𝓝[>] t₀, height r v₀ s = height r v₀ t₀ := by
      filter_upwards [nhdsWithin_le_nhds hfr, Ioo_mem_nhdsGT (by linarith : t₀ < t₀ + η)]
        with s hs1 hs2
      refine le_antisymm (hanti t₀ s (by simpa using hη) ?_ hs2.1) (not_lt.1 hs1)
      rw [abs_lt]; constructor <;> linarith [hs2.1, hs2.2]
    exact hev.frequently.filter_mono (nhdsGT_le_nhdsNE t₀)

/-- A continuous real function without local extrema is strictly monotone or strictly
antitone. -/
theorem strictMono_or_strictAnti_of_forall_not {α : ℝ → ℝ} (hα : Continuous α)
    (h : ∀ t, ¬ IsLocalMax α t ∧ ¬ IsLocalMin α t) : StrictMono α ∨ StrictAnti α := by
  have key : ∀ a b, a < b → α a ≠ α b := by
    intro a b hab heq
    obtain ⟨p, hp, hpmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hα.continuousOn
    obtain ⟨q, hq, hqmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hα.continuousOn
    have hend : ∀ x ∈ Icc a b, x ∉ Ioo a b → α x = α a := by
      intro x hx hxn
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · rw [h1]
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · rw [h2, heq]
      · exact absurd ⟨h1, h2⟩ hxn
    by_cases hpi : p ∈ Ioo a b
    · exact (h p).1 (hpmax.isLocalMax (Icc_mem_nhds hpi.1 hpi.2))
    by_cases hqi : q ∈ Ioo a b
    · exact (h q).2 (hqmin.isLocalMin (Icc_mem_nhds hqi.1 hqi.2))
    have hpa := hend p hp hpi
    have hqa := hend q hq hqi
    set m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have h1 : α m ≤ α p := hpmax (Ioo_subset_Icc_self hm)
    have h2 : α q ≤ α m := hqmin (Ioo_subset_Icc_self hm)
    have hmmax : IsMaxOn α (Icc a b) m := fun x hx => by
      have : α x ≤ α p := hpmax hx
      change α x ≤ α m
      linarith
    exact (h m).1 (hmmax.isLocalMax (Icc_mem_nhds hm.1 hm.2))
  refine hα.strictMono_of_inj fun a b hab => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key a b hlt hab
  · exact key b a hgt hab.symm

/-- The norm of `a e₁ + b e₂` for orthonormal `e₁, e₂` and `a² + b² = 1` is `1`. -/
theorem norm_smul_add_smul_eq_one {e₁ e₂ : Space} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ‖a • e₁ + b • e₂‖ = 1 := by
  have hsq : ‖a • e₁ + b • e₂‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h₁₂,
      h₁, h₂, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [sq_abs a, sq_abs b]
  have := norm_nonneg (a • e₁ + b • e₂)
  nlinarith

/-- **Planar case.** Let `r` be a smooth knot such that every unit direction with a nonconstant
height has at least two strict local maxima of the height in `[0, 2π)`. If the height in a unit
direction `B` is constant, then the height in some nonzero direction has three bumps in a
period. -/
theorem hasThreeBumps_of_planar (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v)
    {B : Space} (hB : ‖B‖ = 1) (hconst : ∀ t, height r B t = height r B 0) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  classical
  have hBr' := inner_deriv_eq_zero_of_const hr hconst
  -- an orthonormal frame `B, e₁, e₂`
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := Space) (ι := Fin 3) (by simp) (v := fun _ => B) (s := {0}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [mem_singleton_iff] at hi hj
      subst hi hj
      simp [hB])
  have hb0 : b 0 = B := hb 0 rfl
  set e₁ := b 1 with he₁
  set e₂ := b 2 with he₂
  have hdec : ∀ y : Space, y = inner ℝ B y • B + inner ℝ e₁ y • e₁ + inner ℝ e₂ y • e₂ := by
    intro y
    conv_lhs => rw [← b.sum_repr' y]
    rw [Fin.sum_univ_three, hb0]
  have hn₁ : ‖e₁‖ = 1 := b.orthonormal.1 1
  have hn₂ : ‖e₂‖ = 1 := b.orthonormal.1 2
  have h₁₂ : inner ℝ e₁ e₂ = 0 := b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  -- the curve in the plane, as a complex curve
  set z : ℝ → ℂ := fun t => ((height r e₁ t : ℝ) : ℂ) + ((height r e₂ t : ℝ) : ℂ) * Complex.I
    with hz
  have hzd : ∀ t, HasDerivAt z (((inner ℝ e₁ (deriv r t) : ℝ) : ℂ) +
      ((inner ℝ e₂ (deriv r t) : ℝ) : ℂ) * Complex.I) t := fun t =>
    (hasDerivAt_height hr e₁ t).ofReal_comp.add
      ((hasDerivAt_height hr e₂ t).ofReal_comp.mul_const Complex.I)
  have hderiv : ∀ t, deriv z t = ((inner ℝ e₁ (deriv r t) : ℝ) : ℂ) +
      ((inner ℝ e₂ (deriv r t) : ℝ) : ℂ) * Complex.I := fun t => (hzd t).deriv
  have hre : ∀ t, (deriv z t).re = inner ℝ e₁ (deriv r t) := fun t => by simp [hderiv]
  have him : ∀ t, (deriv z t).im = inner ℝ e₂ (deriv r t) := fun t => by simp [hderiv]
  have hzdiff : Differentiable ℝ z := fun t => (hzd t).differentiableAt
  have hzcont : Continuous (deriv z) := by
    rw [show deriv z = _ from funext hderiv]
    have c1 : Continuous fun t => inner ℝ e₁ (deriv r t) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_inner_deriv hr e₁ t).continuousAt
    have c2 : Continuous fun t => inner ℝ e₂ (deriv r t) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_inner_deriv hr e₂ t).continuousAt
    fun_prop
  have hzne : ∀ t, deriv z t ≠ 0 := by
    intro t h0
    have h1 : inner ℝ e₁ (deriv r t) = 0 := by rw [← hre, h0, Complex.zero_re]
    have h2' : inner ℝ e₂ (deriv r t) = 0 := by rw [← him, h0, Complex.zero_im]
    apply hr.regular t
    unfold velocity
    rw [hdec (deriv r t), hBr' t, h1, h2']
    simp
  have hzper : Function.Periodic z period := fun t => by
    simp only [hz, periodic_height hr e₁ t, periodic_height hr e₂ t]
  have hzinj : InjOn z (Ico 0 period) := by
    intro s hs t ht hst
    have h1 := congrArg Complex.re hst
    have h2' := congrArg Complex.im hst
    simp only [hz, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im] at h1 h2'
    refine hr.injective_on_period hs ht ?_
    rw [hdec (r s), hdec (r t)]
    have hBs : inner ℝ B (r s) = inner ℝ B (r t) := (hconst s).trans (hconst t).symm
    simp only [height] at h1 h2'
    rw [hBs, show inner ℝ e₁ (r s) = inner ℝ e₁ (r t) by linarith,
      show inner ℝ e₂ (r s) = inner ℝ e₂ (r t) by linarith]
  -- a continuous angle of the velocity
  obtain ⟨α, hα, hαz⟩ := exists_continuous_angle_deriv hzcont hzne
  set N : ℝ → ℝ := fun t => ‖deriv z t‖ with hN
  have hN0 : ∀ t, 0 < N t := fun t => norm_pos_iff.2 (hzne t)
  have hcos : ∀ t, inner ℝ e₁ (deriv r t) = N t * Real.cos (α t) := fun t => by
    rw [← hre, hαz t, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hsin : ∀ t, inner ℝ e₂ (deriv r t) = N t * Real.sin (α t) := fun t => by
    rw [← him, hαz t, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hrot := angle_add_period_sub period_pos hzdiff hzcont hzper hzinj hα hzne hαz
  -- the inner product with a unit vector of the plane
  have hinner : ∀ a c : ℝ, ∀ t, inner ℝ (a • e₁ + c • e₂) (deriv r t) =
      N t * (a * Real.cos (α t) + c * Real.sin (α t)) := fun a c t => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hcos, hsin]; ring
  by_cases hext : ∃ t₀, IsLocalMax α t₀ ∨ IsLocalMin α t₀
  · obtain ⟨t₀, hloc⟩ := hext
    set s : ℝ := if IsLocalMax α t₀ then 1 else -1 with hs
    set v₀ : Space := (-(s * Real.sin (α t₀))) • e₁ + (s * Real.cos (α t₀)) • e₂ with hv₀
    have hs2 : s ^ 2 = 1 := by rw [hs]; split_ifs <;> norm_num
    have hv₀n : ‖v₀‖ = 1 := norm_smul_add_smul_eq_one hn₁ hn₂ h₁₂ (by
      nlinarith [Real.sin_sq_add_cos_sq (α t₀)])
    have hv₀r : ∀ t, inner ℝ v₀ (deriv r t) = s * N t * Real.sin (α t - (α t₀)) := fun t => by
      rw [hv₀, hinner, Real.sin_sub]; ring
    -- near `t₀`, `s sin (α - (α t₀)) ≤ 0`
    have hnear : ∀ᶠ t in 𝓝 t₀, s * Real.sin (α t - (α t₀)) ≤ 0 := by
      have hc : ∀ᶠ t in 𝓝 t₀, dist (α t) (α t₀) < π :=
        (hα.tendsto t₀).eventually (Metric.ball_mem_nhds _ Real.pi_pos)
      by_cases hmax : IsLocalMax α t₀
      · filter_upwards [hc, hmax] with t ht hmt
        rw [Real.dist_eq, abs_lt] at ht
        simp only [hs, hmax, ite_true, one_mul]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      · have hmin : IsLocalMin α t₀ := hloc.resolve_left hmax
        filter_upwards [hc, hmin] with t ht hmt
        rw [Real.dist_eq, abs_lt] at ht
        simp only [hs, hmax, ite_false, neg_one_mul, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hnear
    refine hasThreeBumps_of_antitone hr h2 hv₀n (t₀ := t₀) hη (by rw [hv₀r]; simp)
      (fun t ht => ?_) ?_
    · rw [hv₀r]
      have := hη' (y := t) (by rwa [Real.dist_eq])
      have := (hN0 t).le
      nlinarith
    · intro hc
      have h0 := inner_deriv_eq_zero_of_const hr hc
      apply false_of_inner_deriv_ne_zero hr (e := Real.cos (α t₀) • e₁ + Real.sin (α t₀) • e₂)
      intro t ht
      rw [hinner] at ht
      have hsn : Real.sin (α t - (α t₀)) = 0 := by
        have := h0 t
        rw [hv₀r] at this
        have hs0 : s ≠ 0 := by intro h; rw [h] at hs2; norm_num at hs2
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hs0 (hN0 t).ne')
      have hcs : Real.cos (α t₀) * Real.cos (α t) + Real.sin (α t₀) * Real.sin (α t) =
          Real.cos (α t - (α t₀)) := by rw [Real.cos_sub]; ring
      rw [hcs] at ht
      have := Real.sin_sq_add_cos_sq (α t - (α t₀))
      rcases mul_eq_zero.1 ht with h | h
      · exact (hN0 t).ne' h
      · rw [hsn, h] at this; norm_num at this
  · push Not at hext
    exfalso
    have hmono := strictMono_or_strictAnti_of_forall_not hα fun t => hext t
    -- the height in the direction `e₁` is not constant
    have hnc : ∃ t, height r e₁ t ≠ height r e₁ 0 := by
      by_contra hc
      push Not at hc
      have h0 := inner_deriv_eq_zero_of_const hr hc
      apply false_of_inner_deriv_ne_zero hr (e := e₂)
      intro t ht
      have hc0 : Real.cos (α t) = 0 := by
        have := h0 t; rw [hcos] at this
        exact (mul_eq_zero.1 this).resolve_left (hN0 t).ne'
      rw [hsin] at ht
      have := Real.sin_sq_add_cos_sq (α t)
      rcases mul_eq_zero.1 ht with h | h
      · exact (hN0 t).ne' h
      · rw [h, hc0] at this; norm_num at this
    have h2e := h2 e₁ hn₁ hnc
    -- every strict local maximum has `cos α = 0` and a fixed value of `sin α`
    set σ : ℝ := if StrictMono α then 1 else -1 with hσ
    have hmax : ∀ t, IsStrictLocalMaxAt (height r e₁) t →
        Real.cos (α t) = 0 ∧ Real.sin (α t) = σ := by
      intro t ht
      have hd : inner ℝ e₁ (deriv r t) = 0 :=
        (isLocalMax_of_isStrictLocalMaxAt ht).hasDerivAt_eq_zero (hasDerivAt_height hr e₁ t)
      have hc0 : Real.cos (α t) = 0 := by
        rw [hcos] at hd; exact (mul_eq_zero.1 hd).resolve_left (hN0 t).ne'
      refine ⟨hc0, ?_⟩
      have hsq := Real.sin_sq_add_cos_sq (α t)
      rw [hc0] at hsq
      -- the bad sign makes the height decrease just before `t`
      have hbad : Real.sin (α t) ≠ -σ := by
        intro hsσ
        unfold IsStrictLocalMaxAt at ht
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ht
        obtain ⟨ε₁, hε₁, hε₁'⟩ := ht
        obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff.1
          ((hα.tendsto t).eventually (Metric.ball_mem_nhds _ Real.pi_pos))
        set m := min ε₁ ε₂ / 2 with hm
        have e1 := min_le_left ε₁ ε₂
        have e2 := min_le_right ε₁ ε₂
        have hm0 : 0 < m := by positivity
        have hlt : height r e₁ (t - m) < height r e₁ t :=
          hε₁' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
            (mem_compl_singleton_iff.2 (by linarith : t - m < t).ne)
        have hgt : height r e₁ t < height r e₁ (t - m) := by
          refine lt_of_deriv_neg_Ioo (hasDerivAt_height hr e₁) (by linarith) fun y hy => ?_
          have hyd : dist (α y) (α t) < π :=
            hε₂' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
          rw [Real.dist_eq, abs_lt] at hyd
          have hcy : Real.cos (α y) = -Real.sin (α t) * Real.sin (α y - α t) := by
            have : α y = α t + (α y - α t) := by ring
            rw [this, Real.cos_add, hc0]
            simp
          rw [hcos]
          refine mul_neg_of_pos_of_neg (hN0 y) ?_
          rw [hcy, hsσ, neg_neg]
          rcases hmono with hm' | hm'
          · have hlt' : α y < α t := hm' hy.2
            simp only [hσ, hm', ite_true, one_mul]
            exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
          · have hgt' : α t < α y := hm' hy.2
            have hnm : ¬ StrictMono α := fun h => by
              have := h hy.2; linarith
            simp only [hσ, hnm, ite_false, neg_one_mul, neg_neg_iff_pos]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
      have hσ2 : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
      have : Real.sin (α t) = 1 ∨ Real.sin (α t) = -1 := by
        have h' : (Real.sin (α t) - 1) * (Real.sin (α t) + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 h' with h | h
        · left; linarith
        · right; linarith
      rcases hσ2 with h | h <;> rcases this with h' | h' <;> rw [h] at hbad ⊢
      · exact h'
      · exact absurd h' (by simpa using hbad)
      · exact absurd h' (by simpa using hbad)
      · exact h'
    -- hence at most one strict local maximum in a period
    have hle : maxCount r e₁ ≤ 1 := by
      unfold maxCount
      rw [encard_le_one_iff]
      have hp := period_pos
      have key : ∀ a c, a ∈ Ico (0 : ℝ) period → c ∈ Ico (0 : ℝ) period → a < c →
          IsStrictLocalMaxAt (height r e₁) a → IsStrictLocalMaxAt (height r e₁) c → False := by
        intro a c ha hc hac ma mc
        obtain ⟨ca, sa⟩ := hmax a ma
        obtain ⟨cc, sc⟩ := hmax c mc
        have hcos1 : Real.cos (α c - α a) = 1 := by
          rw [Real.cos_sub, ca, cc, sa, sc]
          have hσ2 : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
          rcases hσ2 with h | h <;> rw [h] <;> norm_num
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcos1
        have hcl : c < a + period := by linarith [ha.1, hc.2]
        -- `0 < |α c - α a| < 2π`
        have hbound : 0 < |α c - α a| ∧ |α c - α a| < 2 * π := by
          rcases hmono with hm' | hm'
          · have h1 := hm' hac
            have h2' := hm' hcl
            have hrot' : α (a + period) - α a = 2 * π := by
              rcases hrot with h | h
              · exact h a
              · have := h a; have := hm' (show a < a + period by linarith)
                linarith [Real.pi_pos]
            rw [abs_of_pos (by linarith)]; constructor <;> linarith
          · have h1 := hm' hac
            have h2' := hm' hcl
            have hrot' : α (a + period) - α a = -(2 * π) := by
              rcases hrot with h | h
              · have := h a; have := hm' (show a < a + period by linarith)
                linarith [Real.pi_pos]
              · exact h a
            rw [abs_of_neg (by linarith)]; constructor <;> linarith
        rw [← hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hbound
        have h1 : (0 : ℝ) < |(n : ℝ)| := pos_of_mul_pos_left hbound.1 (by positivity)
        have h2' : |(n : ℝ)| < 1 := by nlinarith [hbound.2]
        have : |n| < 1 := by exact_mod_cast (show ((|n| : ℤ) : ℝ) < 1 by push_cast; exact h2')
        have : 0 < |n| := by exact_mod_cast (show (0 : ℝ) < ((|n| : ℤ) : ℝ) by push_cast; exact h1)
        omega
      rintro a c ⟨ha, ma⟩ ⟨hc, mc⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact key a c ha hc h ma mc
      · exact key c a hc ha h mc ma
    have := h2e.trans hle
    norm_num at this

end MathlibExt.Geometry.FaryMilnor.Birth
