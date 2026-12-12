/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Isotopy
public import MathlibExt.Geometry.FaryMilnor.Perturbation

/-!
# A unimodal direction gives a Morse unimodal curve

If the height of a smooth knot in a unit direction is nonconstant with a single strict local
maximum per period, the knot is `C¹`-isotopic to a Morse unimodal curve in that direction: the
height increases on one arc and decreases on the other, and a small perturbation along the
direction makes both extrema nondegenerate and removes the degenerate critical points.

## Proof outline

The height `h` is real-analytic, `2π`-periodic and nonconstant, so its level sets are discrete
and every local maximum of `h` is strict. Let `t₂` be a global maximum and `t₁` a global minimum
with `t₂ - 2π < t₁ < t₂`. Any interior maximum of `h` on a subinterval of `[t₁, t₂]` or
`[t₂, t₁ + 2π]` would be a second strict local maximum in a period, so `h` is monotone on
`[t₁, t₂]` and antitone on `[t₂, t₁ + 2π]`. With `u = t - (t₁ + t₂) / 2`, `α = (t₂ - t₁) / 2`
and `b = cos α`, the smooth `2π`-periodic function `w = sin u / (1 - b cos u)` has derivative
`(cos u - b) / (1 - b cos u) ^ 2`, positive on `(t₁, t₂)`, negative on `(t₂, t₁ + 2π)`, with
nondegenerate zeros at `t₁` and `t₂`. The curves `r + (s ε w) • v`, `s ∈ [0, 1]`, are uniformly
`C¹`-close to `r` for small `ε > 0`, hence form a `C¹` isotopy, and the height of the last one
is `h + ε w`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

namespace Morse

/-- A strict local maximum, in terms of distances. -/
private lemma isStrictLocalMaxAt_iff {f : ℝ → ℝ} {t : ℝ} :
    IsStrictLocalMaxAt f t ↔ ∃ ε > 0, ∀ s, dist s t < ε → s ≠ t → f s < f t := by
  unfold IsStrictLocalMaxAt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  simp only [mem_compl_iff, mem_singleton_iff]

/-- Strict local maxima of an `a`-periodic function are invariant under translation by `a`. -/
private lemma IsStrictLocalMaxAt.add_period {f : ℝ → ℝ} {a t : ℝ} (hf : Function.Periodic f a)
    (h : IsStrictLocalMaxAt f t) : IsStrictLocalMaxAt f (t + a) := by
  rw [isStrictLocalMaxAt_iff] at h ⊢
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun s hs hne => ?_⟩
  have hd : dist (s - a) t = dist s (t + a) := by
    rw [Real.dist_eq, Real.dist_eq]; ring_nf
  have := h (s - a) (hd ▸ hs) (fun he => hne (by rw [← he]; ring))
  rwa [hf.sub_eq, ← hf t] at this

/-- An integer multiple of `p > 0` does not lie in `(-p, 0) ∪ (0, p)`. -/
private lemma zsmul_notMem {n : ℤ} {p : ℝ} (hp : 0 < p) (h : (n • p : ℝ) ∈ Ioo (-p) 0 ∪ Ioo 0 p) :
    False := by
  rw [zsmul_eq_mul] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : (n : ℝ) < 0 := by nlinarith
    have h4 : (-1 : ℝ) < n := by nlinarith
    have : n < 0 := by exact_mod_cast h3
    have : -1 < n := by exact_mod_cast h4
    omega
  · have h3 : (0 : ℝ) < n := by nlinarith
    have h4 : (n : ℝ) < 1 := by nlinarith
    have : 0 < n := by exact_mod_cast h3
    have : n < 1 := by exact_mod_cast h4
    omega

/-- A nonconstant real-analytic function on `ℝ` takes each of its values only at isolated
points. -/
private lemma eventually_ne_of_analyticOnNhd {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hnc : ∃ t, f t ≠ f 0) (c : ℝ) : ∀ᶠ s in 𝓝[≠] c, f s ≠ f c := by
  rcases (hf c (mem_univ _)).eventually_eq_or_eventually_ne
      (analyticAt_const (v := f c)) with h | h
  · obtain ⟨t, ht⟩ := hnc
    have := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (mem_univ c) h
    exact absurd ((this (mem_univ t)).trans (this (mem_univ 0)).symm) ht
  · exact h

/-- **Shape of a unimodal periodic function.** A continuous `p`-periodic nonconstant function
whose level sets are discrete and whose strict local maxima are all congruent modulo `p` has a
global minimum `t₁` and a global maximum `t₂` with `t₁ < t₂ < t₁ + p`, increases on `[t₁, t₂]`
and decreases on `[t₂, t₁ + p]`. -/
private lemma exists_unimodal {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hf : Continuous f)
    (hper : Function.Periodic f p) (hnc : ∃ t, f t ≠ f 0)
    (hiso : ∀ c, ∀ᶠ s in 𝓝[≠] c, f s ≠ f c)
    (huniq : ∀ x y, IsStrictLocalMaxAt f x → IsStrictLocalMaxAt f y → ∃ n : ℤ, y - x = n • p) :
    ∃ t₁ t₂, t₁ < t₂ ∧ t₂ < t₁ + p ∧ (∀ t, f t₁ ≤ f t) ∧ (∀ t, f t ≤ f t₂) ∧
      MonotoneOn f (Icc t₁ t₂) ∧ AntitoneOn f (Icc t₂ (t₁ + p)) := by
  have hK := hper.compact_of_continuous hp.ne' hf
  obtain ⟨_, ⟨t₂, rfl⟩, ht₂⟩ := hK.exists_isGreatest (range_nonempty f)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hK.exists_isLeast (range_nonempty f)
  have hmax : ∀ t, f t ≤ f t₂ := fun t => ht₂ ⟨t, rfl⟩
  have hm' : ∀ t, f m ≤ f t := fun t => hm ⟨t, rfl⟩
  set t₁ := toIocMod hp (t₂ - p) m with ht₁_def
  have ht₁mem : t₁ ∈ Ioc (t₂ - p) t₂ := by
    have := toIocMod_mem_Ioc hp (t₂ - p) m
    rwa [sub_add_cancel] at this
  have hft₁ : f t₁ = f m := by
    rw [ht₁_def, ← self_sub_toIocDiv_zsmul, hper.sub_zsmul_eq]
  have hmin : ∀ t, f t₁ ≤ f t := fun t => hft₁ ▸ hm' t
  have hne : t₁ ≠ t₂ := by
    rintro he
    obtain ⟨t, ht⟩ := hnc
    have h1 : f t = f t₁ := le_antisymm (he ▸ hmax t) (hmin t)
    have h2 : f 0 = f t₁ := le_antisymm (he ▸ hmax 0) (hmin 0)
    exact ht (h1.trans h2.symm)
  have h12 : t₁ < t₂ := lt_of_le_of_ne ht₁mem.2 hne
  have h21 : t₂ < t₁ + p := by linarith [ht₁mem.1]
  have hstrict : ∀ c, IsLocalMax f c → IsStrictLocalMaxAt f c := fun c hc =>
    ((hc.filter_mono nhdsWithin_le_nhds).and (hiso c)).mono fun s hs => lt_of_le_of_ne hs.1 hs.2
  have hmax₂ : IsStrictLocalMaxAt f t₂ := hstrict t₂ (Eventually.of_forall hmax)
  have hno : ∀ c, IsLocalMax f c → c ∈ Ioo (t₂ - p) t₂ ∪ Ioo t₂ (t₂ + p) → False := by
    intro c hc hcI
    obtain ⟨n, hn⟩ := huniq t₂ c hmax₂ (hstrict c hc)
    refine zsmul_notMem hp (n := n) ?_
    rw [← hn]
    rcases hcI with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  refine ⟨t₁, t₂, h12, h21, hmin, hmax, ?_, ?_⟩
  · intro a ha b hb hab
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (ha.1.trans hab))
      hf.continuousOn
    have hca : f a ≤ f c := hcmax ⟨ha.1, hab⟩
    have hc1 : c ≠ t₁ := by rintro rfl; linarith [hmin b]
    have hc2 : c ≠ b := by rintro rfl; linarith
    have hcI : c ∈ Ioo t₁ b := ⟨lt_of_le_of_ne hc.1 (Ne.symm hc1), lt_of_le_of_ne hc.2 hc2⟩
    exact hno c (hcmax.isLocalMax (Icc_mem_nhds hcI.1 hcI.2))
      (Or.inl ⟨by linarith [ht₁mem.1, hcI.1], by linarith [hb.2, hcI.2]⟩)
  · intro a ha b hb hab
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hab.trans hb.2))
      hf.continuousOn
    have hcb : f b ≤ f c := hcmax ⟨hab, hb.2⟩
    have hc1 : c ≠ a := by rintro rfl; linarith
    have hc2 : c ≠ t₁ + p := by rintro rfl; linarith [hmin a, hper t₁]
    have hcI : c ∈ Ioo a (t₁ + p) := ⟨lt_of_le_of_ne hc.1 (Ne.symm hc1), lt_of_le_of_ne hc.2 hc2⟩
    exact hno c (hcmax.isLocalMax (Icc_mem_nhds hcI.1 hcI.2))
      (Or.inr ⟨by linarith [ha.1, hcI.1], by linarith [ht₁mem.2, hcI.2]⟩)

/-- If `φ a = 0`, `φ` is nonnegative on `(a, b)` and `φ` has derivative `φ'` at `a`, then
`φ' ≥ 0`. -/
private lemma nonneg_of_hasDerivAt_of_right {φ : ℝ → ℝ} {a b φ' : ℝ} (hab : a < b)
    (hd : HasDerivAt φ φ' a) (h0 : φ a = 0) (hpos : ∀ t ∈ Ioo a b, 0 ≤ φ t) : 0 ≤ φ' := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi a) (lt_irrefl a)).1
    hd.hasDerivWithinAt
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg (hpos t ht) (sub_nonneg.2 ht.1.le)

/-- The derivative of a periodic function is periodic. -/
private lemma periodic_deriv {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := fun t => by
  rw [← deriv_comp_add_const f c t, show (fun x => f (x + c)) = f from funext hf]

/-- A continuous periodic function is bounded. -/
private lemma exists_abs_le {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (hf : Continuous f)
    (hper : Function.Periodic f c) : ∃ M, ∀ t, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hper.isBounded_of_continuous hc hf)
  exact ⟨M, fun t => hM _ ⟨t, rfl⟩⟩

/-- **A periodic bump.** For `t₁ < t₂ < t₁ + 2π` there is a smooth `2π`-periodic function `w`
whose derivative is positive on `(t₁, t₂)` and negative on `(t₂, t₁ + 2π)`, with
`w''(t₁) > 0` and `w''(t₂) < 0`. -/
private lemma exists_bump {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (h21 : t₂ < t₁ + period) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ Function.Periodic w period ∧
      (∀ t ∈ Ioo t₁ t₂, 0 < deriv w t) ∧ (∀ t ∈ Ioo t₂ (t₁ + period), deriv w t < 0) ∧
      0 < deriv (deriv w) t₁ ∧ deriv (deriv w) t₂ < 0 := by
  have hper2 : period = 2 * π := rfl
  set c := (t₁ + t₂) / 2 with hc
  set α := (t₂ - t₁) / 2 with hα
  set b := Real.cos α with hb
  have hα0 : 0 < α := by rw [hα]; linarith
  have hαπ : α < π := by rw [hα]; linarith
  have hb1 : b < 1 := by
    rw [hb, ← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ.le hα0
  have hb2 : -1 < b := by
    rw [hb, ← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le le_rfl hαπ
  have hbabs : |b| < 1 := abs_lt.2 ⟨hb2, hb1⟩
  have hDpos : ∀ u : ℝ, 0 < 1 - b * Real.cos u := fun u => by
    have : |b * Real.cos u| < 1 := lt_of_le_of_lt (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hbabs
    linarith [(abs_lt.1 this).2]
  have hsin : ∀ t, HasDerivAt (fun t => Real.sin (t - c)) (Real.cos (t - c)) t := fun t =>
    ((hasDerivAt_id' t).sub_const c).sin.congr_deriv (mul_one _)
  have hcos : ∀ t, HasDerivAt (fun t => Real.cos (t - c)) (-Real.sin (t - c)) t := fun t =>
    ((hasDerivAt_id' t).sub_const c).cos.congr_deriv (by ring)
  have hD : ∀ t, HasDerivAt (fun t => 1 - b * Real.cos (t - c)) (b * Real.sin (t - c)) t :=
    fun t => (((hcos t).const_mul b).const_sub 1).congr_deriv (by ring)
  let w : ℝ → ℝ := fun t => Real.sin (t - c) / (1 - b * Real.cos (t - c))
  let w' : ℝ → ℝ := fun t => (Real.cos (t - c) - b) / (1 - b * Real.cos (t - c)) ^ 2
  have hw : ∀ t, HasDerivAt w (w' t) t := fun t =>
    ((hsin t).div (hD t) (hDpos _).ne').congr_deriv (by
      simp only [w']
      congr 1
      linear_combination (-b) * Real.sin_sq_add_cos_sq (t - c))
  have hderiv : deriv w = w' := funext fun t => (hw t).deriv
  have hw'd : ∀ t, HasDerivAt w' (((-Real.sin (t - c)) * (1 - b * Real.cos (t - c)) ^ 2 -
      (Real.cos (t - c) - b) * ((2 : ℕ) * (1 - b * Real.cos (t - c)) ^ (2 - 1) *
        (b * Real.sin (t - c)))) / ((1 - b * Real.cos (t - c)) ^ 2) ^ 2) t := fun t =>
    ((hcos t).sub_const b).div ((hD t).pow 2) (pow_ne_zero _ (hDpos _).ne')
  have hcos₁ : Real.cos (t₁ - c) - b = 0 := by
    rw [show t₁ - c = -α by rw [hc, hα]; ring, Real.cos_neg, sub_self]
  have hcos₂ : Real.cos (t₂ - c) - b = 0 := by
    rw [show t₂ - c = α by rw [hc, hα]; ring, sub_self]
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun t : ℝ => t - c) := contDiff_id.sub contDiff_const
    exact (Real.contDiff_sin.comp h1).div
      (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp h1)))
      (fun t => (hDpos _).ne')
  · intro t
    simp only [w]
    rw [show t + period - c = (t - c) + 2 * π by rw [hper2]; ring, Real.sin_add_two_pi,
      Real.cos_add_two_pi]
  · intro t ht
    rw [hderiv]
    refine div_pos ?_ (pow_pos (hDpos _) 2)
    rw [sub_pos, ← Real.cos_abs (t - c), hb]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hαπ.le ?_
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · intro t ht
    rw [hderiv]
    refine div_neg_of_neg_of_pos ?_ (pow_pos (hDpos _) 2)
    rw [sub_neg, hb]
    have hu1 : α < t - c := by linarith [ht.1]
    have hu2 : t - c < 2 * π - α := by linarith [ht.2]
    rcases le_or_gt (t - c) π with hu | hu
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le hu hu1
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le (by linarith) (by linarith)
  · rw [hderiv, (hw'd t₁).deriv, hcos₁, zero_mul, sub_zero]
    refine div_pos (mul_pos ?_ (pow_pos (hDpos _) 2)) (pow_pos (pow_pos (hDpos _) 2) 2)
    rw [show t₁ - c = -α by rw [hc, hα]; ring, Real.sin_neg, neg_neg]
    exact hsinα
  · rw [hderiv, (hw'd t₂).deriv, hcos₂, zero_mul, sub_zero]
    refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ?_ (pow_pos (hDpos _) 2))
      (pow_pos (pow_pos (hDpos _) 2) 2)
    rw [show t₂ - c = α by rw [hc, hα]; ring]
    linarith

/-- The perturbation `r t + (s ε w(t)) • v` of a curve `r` along a direction `v`. -/
private def perturb (r : ℝ → Space) (v : Space) (ε : ℝ) (w : ℝ → ℝ) (t s : ℝ) : Space :=
  r t + (s * ε * w t) • v

end Morse

open Morse in
/-- A smooth knot whose height in the unit direction `v` is nonconstant and has exactly one strict
local maximum in `[0, 2π)` is `C¹`-isotopic to a Morse unimodal curve in the direction `v`. -/
theorem exists_isMorseUnimodal {r : ℝ → Space} (hr : IsSmoothKnot r) {v : Space}
    (hv : ‖v‖ = 1) (hnc : ∃ t, height r v t ≠ height r v 0) (h1 : maxCount r v = 1) :
    ∃ r' : ℝ → Space, ∃ t₁ t₂ : ℝ, IsMorseUnimodal r' v t₁ t₂ ∧ C1Isotopic r r' := by
  have hp : 0 < period := by unfold period; positivity
  have hrinf : ContDiff ℝ ∞ r := hr.smooth.of_le le_top
  have hr1 : ContDiff ℝ 1 r := hrinf.of_le (by norm_cast)
  have hrc : Continuous r := hrinf.continuous
  have hrdc : Continuous (deriv r) := hr1.continuous_deriv le_rfl
  have hhω : ContDiff ℝ ω (height r v) := contDiff_const.inner ℝ hr.smooth
  have hh : ContDiff ℝ ∞ (height r v) := hhω.of_le le_top
  have hhd : Differentiable ℝ (height r v) := hh.differentiable (by simp)
  have hhd' : ContDiff ℝ ∞ (deriv (height r v)) := (contDiff_infty_iff_deriv.1 hh).2
  have hper : Function.Periodic (height r v) period := fun t => by
    simp only [height, hr.periodic t]
  -- every strict local maximum of the height is congruent to the unique one in `[0, 2π)`
  have huniq : ∀ x y, IsStrictLocalMaxAt (height r v) x → IsStrictLocalMaxAt (height r v) y →
      ∃ n : ℤ, y - x = n • period := by
    obtain ⟨z, hz⟩ := encard_eq_one.1 h1
    have hmem : ∀ t, IsStrictLocalMaxAt (height r v) t → toIcoMod hp 0 t = z := fun t ht => by
      have : toIcoMod hp 0 t ∈ {t ∈ Ico (0 : ℝ) period | IsStrictLocalMaxAt (height r v) t} := by
        refine ⟨by simpa using toIcoMod_mem_Ico hp 0 t, ?_⟩
        rw [← self_sub_toIcoDiv_zsmul, sub_eq_add_neg, ← neg_zsmul]
        exact IsStrictLocalMaxAt.add_period (hper.zsmul _) ht
      rw [hz] at this
      exact this
    intro x y hx hy
    exact (toIcoMod_eq_toIcoMod hp).1 ((hmem x hx).trans (hmem y hy).symm)
  obtain ⟨t₁, t₂, h12, h21, hmin, hmax, hmono, hanti⟩ :=
    exists_unimodal hp hh.continuous hper hnc
      (eventually_ne_of_analyticOnNhd hhω.analyticOnNhd hnc) huniq
  -- first and second derivative information on the height
  have hd1 : ∀ t ∈ Ioo t₁ t₂, 0 ≤ deriv (height r v) t := fun t ht => by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hmono.derivWithin_nonneg
  have hd2 : ∀ t ∈ Ioo t₂ (t₁ + period), deriv (height r v) t ≤ 0 := fun t ht => by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hanti.derivWithin_nonpos
  have hz1 : deriv (height r v) t₁ = 0 :=
    IsLocalMin.deriv_eq_zero (Eventually.of_forall hmin)
  have hz2 : deriv (height r v) t₂ = 0 :=
    IsLocalMax.deriv_eq_zero (Eventually.of_forall hmax)
  have hdd := fun t => ((hhd'.differentiable (by simp)) t).hasDerivAt
  have hdd1 : 0 ≤ deriv (deriv (height r v)) t₁ :=
    nonneg_of_hasDerivAt_of_right h12 (hdd t₁) hz1 hd1
  have hdd2 : deriv (deriv (height r v)) t₂ ≤ 0 := by
    have := nonneg_of_hasDerivAt_of_right h21 (hdd t₂).neg (by simp [hz2])
      (fun t ht => neg_nonneg.2 (hd2 t ht))
    linarith
  -- the perturbation
  obtain ⟨w, hw, hwper, hw1, hw2, hw3, hw4⟩ := exists_bump h12 h21
  have hwc : Continuous w := hw.continuous
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  have hwd' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.1 hw).2
  have hwdc : Continuous (deriv w) := hwd'.continuous
  obtain ⟨M₁, hM₁⟩ := exists_abs_le hp.ne' hwc hwper
  obtain ⟨M₂, hM₂⟩ := exists_abs_le hp.ne' hwdc (periodic_deriv hwper)
  set M := max M₁ M₂
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) ((hM₁ 0).trans (le_max_left _ _))
  have hH := IsC1KnotIsotopy.const hr1 hr.periodic (fun t => hr.regular t)
    hr.injective_on_period
  obtain ⟨δ, hδ, hstab⟩ := hH.exists_stable
  set ε := δ / (2 * (M + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hεM : ε * M < δ := by
    rw [hε_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hGd : ∀ s t, HasDerivAt (fun t => perturb r v ε w t s)
      (deriv r t + (s * ε * deriv w t) • v) t := fun s t =>
    ((hr1.differentiable (by simp)) t).hasDerivAt.add
      (((hwd t).hasDerivAt.const_mul (s * ε)).smul_const v)
  have hGc : ∀ s, ContDiff ℝ 1 (fun t => perturb r v ε w t s) := fun s =>
    hr1.add ((contDiff_const.mul (hw.of_le (by norm_cast))).smul contDiff_const)
  have hGp : ∀ s, Function.Periodic (fun t => perturb r v ε w t s) period := fun s t => by
    simp only [perturb, hr.periodic t, hwper t]
  have hsmall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, |x| ≤ M → ‖(s * ε * x) • v‖ < δ := by
    intro s hs x hx
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs.1,
      abs_of_pos hε]
    calc s * ε * |x| ≤ 1 * ε * M := by gcongr; exact hs.2
      _ < δ := by linarith
  have hS := hstab (fun t s => perturb r v ε w t s) (fun s _ => hGc s) (fun s _ => hGp s)
    (fun s hs t => by
      simp only [perturb, add_sub_cancel_left]
      exact hsmall s hs _ ((hM₁ t).trans (le_max_left _ _)))
    (fun s hs t => by
      rw [(hGd s t).deriv, add_sub_cancel_left]
      exact hsmall s hs _ ((hM₂ t).trans (le_max_right _ _)))
  have hiso : IsC1KnotIsotopy (fun t s => perturb r v ε w t s) := by
    refine ⟨fun s _ => hGc s, ?_, ?_, fun s _ => hGp s, fun s hs => (hS s hs).1,
      fun s hs => (hS s hs).2⟩
    · exact Continuous.continuousOn (by unfold perturb; fun_prop)
    · have : (fun p : ℝ × ℝ => deriv (fun t => perturb r v ε w t p.2) p.1) =
          fun p => deriv r p.1 + (p.2 * ε * deriv w p.1) • v :=
        funext fun p => (hGd p.2 p.1).deriv
      rw [this]
      exact Continuous.continuousOn (by fun_prop)
  set r' : ℝ → Space := fun t => r t + (ε * w t) • v with hr'
  have hG1 : (fun t => perturb r v ε w t 1) = r' := funext fun t => by
    simp only [perturb, one_mul, hr']
  have hheight : height r' v = fun t => height r v t + ε * w t := funext fun t => by
    simp only [hr', height, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv,
      one_pow, mul_one]
  have hhd'' : deriv (height r' v) = fun t => deriv (height r v) t + ε * deriv w t := by
    rw [hheight]
    exact funext fun t => ((hhd t).hasDerivAt.add ((hwd t).hasDerivAt.const_mul ε)).deriv
  have hsecond : ∀ t, deriv (deriv (height r' v)) t =
      deriv (deriv (height r v)) t + ε * deriv (deriv w) t := fun t => by
    rw [hhd'']
    exact ((hdd t).add (((hwd'.differentiable (by simp)) t).hasDerivAt.const_mul ε)).deriv
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨r', t₁, t₂, ⟨hv, ?_, ?_, ?_, ?_, h12, h21, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hrinf.add ((contDiff_const.mul hw).smul contDiff_const)
  · intro t
    simp only [hr', hr.periodic t, hwper t]
  · rw [← hG1]; exact (hS 1 h1mem).1
  · rw [← hG1]; exact (hS 1 h1mem).2
  · intro t ht
    rw [hhd'']
    linarith [hd1 t ht, mul_pos hε (hw1 t ht)]
  · intro t ht
    rw [hhd'']
    linarith [hd2 t ht, mul_pos hε (neg_pos.2 (hw2 t ht))]
  · rw [hsecond]
    linarith [mul_pos hε hw3]
  · rw [hsecond]
    linarith [mul_pos hε (neg_pos.2 hw4)]
  · refine ⟨fun t s => perturb r v ε w t s, hiso, fun t => ?_, fun t => ?_⟩
    · simp [perturb]
    · exact congrFun hG1 t

end MathlibExt.Geometry.FaryMilnor
