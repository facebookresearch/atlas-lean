/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Isotopy
public import MathlibExt.Geometry.FaryMilnor.Reparam.Angle

/-!
# Height normal form of a Morse unimodal curve

A Morse unimodal curve is `C¹`-isotopic, by an affine change of its height and a
reparametrization, to a curve whose height is exactly `-cos θ`.

Let `h` be the height of the curve `r`, with minimum `m = h t₁` and maximum `M = h t₂`, and let
`ℓ y = c * y + d` be the increasing affine map sending `m` to `-1` and `M` to `1`. The family
`r t + (s * (ℓ (h t) - h t)) • e`, for `s ∈ [0, 1]`, changes only the height, to the strictly
increasing affine function `(1 - s + s * c) * h t + s * d` of `h`, so each stage is regular and
injective on `[0, 2π)`. The last stage `r₁` has height `ℓ ∘ h`, which is cosine-like, so
`FaryMilnor.Reparam.IsCosLike.exists_reparam` gives an increasing lift `φ` of a circle
diffeomorphism with `ℓ (h (φ θ)) = -cos θ`. The family `r₁ ((1 - s) * x + s * φ x)` joins `r₁` to
the curve `r₁ ∘ φ` in height normal form.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

namespace Reparam

private lemma one_sub_add_mul_pos {s a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a) :
    0 < 1 - s + s * a := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · norm_num
  · have := mul_pos hs0 ha
    linarith [hs.2]

private lemma contDiff_height {r : ℝ → Space} {n : WithTop ℕ∞} (hr : ContDiff ℝ n r)
    (e : Space) : ContDiff ℝ n (height r e) :=
  contDiff_const.inner ℝ hr

private lemma hasDerivAt_height_of_hasDerivAt {r : ℝ → Space} {r' : Space} {t : ℝ}
    (hr : HasDerivAt r r' t)
    (e : Space) : HasDerivAt (height r e) (inner ℝ e r') t := by
  have := (hasDerivAt_const t e).inner ℝ hr
  simp only [inner_zero_left, add_zero] at this
  exact this

private lemma inner_self_of_norm {e : Space} (he : ‖e‖ = 1) : inner ℝ e e = 1 := by
  rw [real_inner_self_eq_norm_sq, he, one_pow]

/-- Two points with the same image under a `2π`-periodic map injective on `[0, 2π)` differ by an
integer multiple of `2π`. -/
private lemma exists_int_of_eq {R : ℝ → Space} (hp : Periodic R period)
    (hinj : InjOn R (Ico 0 period)) {x y : ℝ} (h : R x = R y) :
    ∃ n : ℤ, x = y + n * period := by
  have hx := toIcoMod_add_toIcoDiv_zsmul period_pos 0 x
  have hy := toIcoMod_add_toIcoDiv_zsmul period_pos 0 y
  have hRx : R (toIcoMod period_pos 0 x) = R x := by
    conv_rhs => rw [← hx]
    exact (hp.zsmul _ _).symm
  have hRy : R (toIcoMod period_pos 0 y) = R y := by
    conv_rhs => rw [← hy]
    exact (hp.zsmul _ _).symm
  have hmx := toIcoMod_mem_Ico period_pos 0 x
  have hmy := toIcoMod_mem_Ico period_pos 0 y
  rw [zero_add] at hmx hmy
  have heq := hinj hmx hmy (by rw [hRx, hRy, h])
  refine ⟨toIcoDiv period_pos 0 x - toIcoDiv period_pos 0 y, ?_⟩
  rw [zsmul_eq_mul] at hx hy
  push_cast
  linear_combination -hx + hy + heq

/-- Composing a `C¹`, `2π`-periodic, regular curve injective on `[0, 2π)` with an increasing
lift `ψ` of a circle diffeomorphism gives a curve with the same properties. -/
private lemma comp_lift {R : ℝ → Space} (hR : ContDiff ℝ 1 R) (hp : Periodic R period)
    (hreg : ∀ t, deriv R t ≠ 0) (hinj : InjOn R (Ico 0 period)) {ψ ψ' : ℝ → ℝ}
    (hψd : ∀ x, HasDerivAt ψ (ψ' x) x) (hψpos : ∀ x, 0 < ψ' x)
    (hψp : ∀ x, ψ (x + period) = ψ x + period) :
    Periodic (fun x => R (ψ x)) period ∧ (∀ x, deriv (fun x => R (ψ x)) x ≠ 0) ∧
      InjOn (fun x => R (ψ x)) (Ico 0 period) := by
  have hRd : Differentiable ℝ R := hR.differentiable (by simp)
  have hmono : StrictMono ψ :=
    strictMono_of_deriv_pos fun x => by rw [(hψd x).deriv]; exact hψpos x
  refine ⟨fun x => by simp only [hψp, hp (ψ x)], fun x => ?_, fun x hx y hy hxy => ?_⟩
  · have := ((hRd (ψ x)).hasDerivAt.scomp x (hψd x)).deriv
    rw [show (fun x => R (ψ x)) = R ∘ ψ from rfl, this]
    exact smul_ne_zero (hψpos x).ne' (hreg _)
  · obtain ⟨n, hn⟩ := exists_int_of_eq hp hinj hxy
    have hP := period_pos
    rcases lt_trichotomy n 0 with hn0 | rfl | hn0
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hn0
      have h2 : ψ (x + period) ≤ ψ y := by
        rw [hψp]; nlinarith
      have h3 := hmono (show y < x + period by linarith [hy.2, hx.1])
      linarith
    · simp only [Int.cast_zero, zero_mul, add_zero] at hn
      exact hmono.injective hn
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have h2 : ψ (y + period) ≤ ψ x := by
        rw [hψp]; nlinarith
      have h3 := hmono (show x < y + period by linarith [hx.2, hy.1])
      linarith

/-- The affine change of height of a `C^∞`, `2π`-periodic, regular curve injective on `[0, 2π)`,
from `h` to `c * h + d` with `c > 0`, is a `C¹` isotopy of closed curves through smooth curves. -/
private lemma heightFamily {r : ℝ → Space} {e : Space} (he : ‖e‖ = 1) (hr : ContDiff ℝ ∞ r)
    (hp : Periodic r period) (hreg : ∀ t, deriv r t ≠ 0) (hinj : InjOn r (Ico 0 period))
    {c : ℝ} (d : ℝ) (hc : 0 < c) :
    IsC1KnotIsotopy (fun t s => r t + (s * (c * height r e t + d - height r e t)) • e) ∧
      ∀ s, ContDiff ℝ ∞ (fun t => r t + (s * (c * height r e t + d - height r e t)) • e) := by
  have he1 := inner_self_of_norm he
  have hh := contDiff_height hr e
  have hrd : Differentiable ℝ r := hr.differentiable (by simp)
  have hrc : Continuous (deriv r) := hr.continuous_deriv (by simp)
  have hsmooth : ∀ s, ContDiff ℝ ∞
      (fun t => r t + (s * (c * height r e t + d - height r e t)) • e) := fun s =>
    hr.add ((contDiff_const.mul (((contDiff_const.mul hh).add contDiff_const).sub hh)).smul
      contDiff_const)
  have hder : ∀ s t, deriv (fun t => r t + (s * (c * height r e t + d - height r e t)) • e) t =
      deriv r t + (s * (c * inner ℝ e (deriv r t) - inner ℝ e (deriv r t))) • e := by
    intro s t
    have hht := hasDerivAt_height_of_hasDerivAt (hrd t).hasDerivAt e
    have := (hrd t).hasDerivAt.add
      (((((hht.const_mul c).add_const d).sub hht).const_mul s).smul_const e)
    refine this.deriv.trans ?_
    simp
  have hinner : ∀ s t, inner ℝ e (r t + (s * (c * height r e t + d - height r e t)) • e) =
      (1 - s + s * c) * height r e t + s * d := by
    intro s t
    rw [inner_add_right, real_inner_smul_right, he1]
    simp only [height]
    ring
  refine ⟨⟨fun s _ => (hsmooth s).of_le (by simp), ?_, ?_, ?_, ?_, ?_⟩, hsmooth⟩
  · have : Continuous fun p : ℝ × ℝ => inner ℝ e (r p.1) :=
      continuous_const.inner (hr.continuous.comp continuous_fst)
    refine Continuous.continuousOn ?_
    simp only [height]
    fun_prop
  · have hfun : (fun p : ℝ × ℝ =>
        deriv (fun t => r t + (p.2 * (c * height r e t + d - height r e t)) • e) p.1) =
        fun p => deriv r p.1 +
          (p.2 * (c * inner ℝ e (deriv r p.1) - inner ℝ e (deriv r p.1))) • e :=
      funext fun p => hder p.2 p.1
    rw [hfun]
    have : Continuous fun p : ℝ × ℝ => inner ℝ e (deriv r p.1) :=
      continuous_const.inner (hrc.comp continuous_fst)
    refine Continuous.continuousOn ?_
    fun_prop
  · intro s _ t
    have hhp : height r e (t + period) = height r e t := by simp only [height, hp t]
    simp only [hp t, hhp]
  · intro s hs t h0
    rw [hder] at h0
    have hpos := one_sub_add_mul_pos hs hc
    have h1 := congrArg (inner ℝ e) h0
    rw [inner_add_right, real_inner_smul_right, he1, inner_zero_right] at h1
    have h2 : inner ℝ e (deriv r t) = 0 := by
      have : (1 - s + s * c) * inner ℝ e (deriv r t) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    rw [h2] at h0
    simp only [mul_zero, sub_zero, zero_smul, add_zero] at h0
    exact hreg t h0
  · intro s hs x hx y hy hxy
    have hpos := one_sub_add_mul_pos hs hc
    have h1 := congrArg (inner ℝ e) hxy
    simp only [hinner] at h1
    have h2 : height r e x = height r e y := by
      have : (1 - s + s * c) * (height r e x - height r e y) = 0 := by linear_combination h1
      linarith [(mul_eq_zero.1 this).resolve_left hpos.ne']
    simp only [h2] at hxy
    exact hinj hx hy (add_right_cancel hxy)

/-- The reparametrization family `R ((1 - s) * x + s * φ x)` of a `C¹`, `2π`-periodic, regular curve
injective on `[0, 2π)`, for a `C¹` increasing lift `φ` of a circle diffeomorphism, is a `C¹`
isotopy of closed curves. -/
private lemma reparamFamily {R : ℝ → Space} (hR : ContDiff ℝ 1 R) (hp : Periodic R period)
    (hreg : ∀ t, deriv R t ≠ 0) (hinj : InjOn R (Ico 0 period)) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφpos : ∀ x, 0 < deriv φ x)
    (hφp : ∀ x, φ (x + period) = φ x + period) :
    IsC1KnotIsotopy (fun x s => R ((1 - s) * x + s * φ x)) := by
  have hRd : Differentiable ℝ R := hR.differentiable (by simp)
  have hRc : Continuous (deriv R) := hR.continuous_deriv le_rfl
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφc : Continuous φ := hφ.continuous
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hψd : ∀ s x, HasDerivAt (fun x => (1 - s) * x + s * φ x) (1 - s + s * deriv φ x) x := by
    intro s x
    have := ((hasDerivAt_id' x).const_mul (1 - s)).add ((hφd x).hasDerivAt.const_mul s)
    exact this.congr_deriv (by ring)
  have hder : ∀ s x, deriv (fun x => R ((1 - s) * x + s * φ x)) x =
      (1 - s + s * deriv φ x) • deriv R ((1 - s) * x + s * φ x) := by
    intro s x
    exact ((hRd _).hasDerivAt.scomp x (hψd s x)).deriv
  have hψp : ∀ s x, (1 - s) * (x + period) + s * φ (x + period) =
      (1 - s) * x + s * φ x + period := by
    intro s x; rw [hφp]; ring
  have hstage : ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun x => R ((1 - s) * x + s * φ x)) period ∧
      (∀ x, deriv (fun x => R ((1 - s) * x + s * φ x)) x ≠ 0) ∧
      InjOn (fun x => R ((1 - s) * x + s * φ x)) (Ico 0 period) := fun s hs =>
    comp_lift hR hp hreg hinj (hψd s) (fun x => one_sub_add_mul_pos hs (hφpos x)) (hψp s)
  refine ⟨fun s _ => hR.comp ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ)),
    ?_, ?_, fun s hs => (hstage s hs).1, fun s hs => (hstage s hs).2.1,
    fun s hs => (hstage s hs).2.2⟩
  · exact (hR.continuous.comp (by fun_prop)).continuousOn
  · have hfun : (fun p : ℝ × ℝ => deriv (fun t => R ((1 - p.2) * t + p.2 * φ t)) p.1) =
        fun p => (1 - p.2 + p.2 * deriv φ p.1) • deriv R ((1 - p.2) * p.1 + p.2 * φ p.1) :=
      funext fun p => hder p.2 p.1
    rw [hfun]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (1 - p.2 + p.2 * deriv φ p.1) • deriv R ((1 - p.2) * p.1 + p.2 * φ p.1)).continuousOn

private lemma deriv_affine {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c d : ℝ) :
    deriv (fun t => c * g t + d) = fun t => c * deriv g t :=
  funext fun t => (((hg t).hasDerivAt.const_mul c).add_const d).deriv

/-- An increasing affine change `c * h + d` of the height of a Morse unimodal curve sending the
minimum to `-1` and the maximum to `1` is cosine-like. -/
private lemma isCosLike_affine {r : ℝ → Space} {e : Space} {t₁ t₂ : ℝ}
    (h : IsMorseUnimodal r e t₁ t₂) {c d : ℝ} (hc : 0 < c) (hmin : c * height r e t₁ + d = -1)
    (hmax : c * height r e t₂ + d = 1) :
    IsCosLike (fun t => c * height r e t + d) t₁ t₂ := by
  have hh := contDiff_height h.smooth e
  have hhd : Differentiable ℝ (height r e) := hh.differentiable (by simp)
  have hh'd : Differentiable ℝ (deriv (height r e)) :=
    (contDiff_infty_iff_deriv.1 hh).2.differentiable (by simp)
  have hd1 := deriv_affine hhd c d
  have hd2 : deriv (deriv fun t => c * height r e t + d) =
      fun t => c * deriv (deriv (height r e)) t := by
    rw [hd1]; simp
  refine ⟨(contDiff_const.mul hh).add contDiff_const, fun t => ?_, h.lt, h.lt_add, hmin, hmax,
    fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · show c * height r e (t + 2 * π) + d = c * height r e t + d
    rw [show height r e (t + 2 * π) = height r e t by
      simp only [height]; rw [show t + 2 * π = t + period from rfl, h.periodic t]]
  · rw [hd1]; exact mul_pos hc (h.deriv_pos t ht)
  · rw [hd1]; exact mul_neg_of_pos_of_neg hc (h.deriv_neg t ht)
  · rw [hd2]; exact mul_pos hc h.deriv2_min
  · rw [hd2]; exact mul_neg_of_pos_of_neg hc h.deriv2_max

end Reparam

open Reparam in
/-- **Normalizing the height.** A Morse unimodal curve in the unit direction $e$ is isotopic,
through closed curves of class $C^1$, to a curve in height normal form for $e$, whose height is
$\theta \mapsto -\cos \theta$. -/
theorem IsMorseUnimodal.exists_isHeightNormalForm {r : ℝ → Space} {e : Space} {t₁ t₂ : ℝ}
    (h : IsMorseUnimodal r e t₁ t₂) :
    ∃ ρ : ℝ → Space, IsHeightNormalForm ρ e ∧ C1Isotopic r ρ := by
  have he1 := inner_self_of_norm h.norm_eq_one
  have hh := contDiff_height h.smooth e
  have hmM : height r e t₁ < height r e t₂ :=
    strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂) hh.continuous.continuousOn
      (fun x hx => h.deriv_pos x (by rwa [interior_Icc] at hx)) ⟨le_rfl, h.lt.le⟩
      ⟨h.lt.le, le_rfl⟩ h.lt
  set m := height r e t₁ with hm_def
  set M := height r e t₂ with hM_def
  have hMm : M - m ≠ 0 := (sub_pos.2 hmM).ne'
  set c := 2 / (M - m) with hc_def
  set d := -(M + m) / (M - m) with hd_def
  have hc : 0 < c := div_pos two_pos (sub_pos.2 hmM)
  have hcm : c * m + d = -1 := by rw [hc_def, hd_def]; field_simp; ring
  have hcM : c * M + d = 1 := by rw [hc_def, hd_def]; field_simp; ring
  obtain ⟨hH₁, hH₁s⟩ := heightFamily h.norm_eq_one h.smooth h.periodic h.regular h.injOn d hc
  set r₁ : ℝ → Space := fun t => r t + ((1 : ℝ) * (c * height r e t + d - height r e t)) • e
    with hr₁_def
  have hr₁ : ContDiff ℝ ∞ r₁ := hH₁s 1
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr₁p : Periodic r₁ period := hH₁.periodic 1 hone
  have hr₁reg : ∀ t, deriv r₁ t ≠ 0 := hH₁.regular 1 hone
  have hr₁inj : InjOn r₁ (Ico 0 period) := hH₁.injOn 1 hone
  have hheight : height r₁ e = fun t => c * height r e t + d := by
    funext t
    simp only [height, hr₁_def, inner_add_right, real_inner_smul_right, he1]
    ring
  have hcos : IsCosLike (height r₁ e) t₁ t₂ := by
    rw [hheight]; exact isCosLike_affine h hc hcm hcM
  obtain ⟨φ, hφ, hφpos, hφp, hφh⟩ := hcos.exists_reparam
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hr₁1 : ContDiff ℝ 1 r₁ := hr₁.of_le (by simp)
  have hH₂ := reparamFamily hr₁1 hr₁p hr₁reg hr₁inj hφ1 hφpos hφp
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hst := comp_lift hr₁1 hr₁p hr₁reg hr₁inj (fun x => (hφd x).hasDerivAt) hφpos hφp
  refine ⟨fun x => r₁ (φ x), ⟨h.norm_eq_one, (hr₁.comp hφ).of_le (by simp), hst.1, hst.2.1,
    hst.2.2, fun x => ?_⟩, C1Isotopic.trans (r₁ := r₁)
    (⟨_, hH₁, fun t => by simp, fun t => rfl⟩ : C1Isotopic r r₁)
    (⟨_, hH₂, fun t => by simp only [sub_zero, one_mul, zero_mul, add_zero],
      fun t => by simp only [sub_self, zero_mul, zero_add, one_mul]⟩ :
      C1Isotopic r₁ fun x => r₁ (φ x))⟩
  have := hφh x
  rw [← this]
  rfl

end MathlibExt.Geometry.FaryMilnor
