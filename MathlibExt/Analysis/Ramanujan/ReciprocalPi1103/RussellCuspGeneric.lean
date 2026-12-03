/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Local algebraic cusp parametrization for a Russell-type curve (generic part)

Nothing here depends on the concrete degree-29 polynomial. The only input is a splitting
`P u v = (v - 1) ^ 15 + u * R u v` with `R` real analytic and `R 0 1 = K > 0`.

* `exists_analytic_implicit`: real-analytic implicit function theorem for `F : ℝ × ℝ → ℝ`
  (from Mathlib's `C^ω` implicit function theorem and `ContDiffAt.analyticAt`).
* `cusp_germ_of_split`: with `t = 1 - v`, `u = t¹⁵ h(t)` one solves `-1 + h R(t¹⁵ h, 1 - t) = 0`
  for an analytic `h` with `h 0 = 1/K`; `b` is the analytic root near `2` of
  `b² - s b + t²⁸ h² = 0`, `s = 2 - t + t²⁹ h²`; `β = t b`, `α = t²⁹ h² / b`. Inverting `β`
  (derivative `2` at `0`) gives an analytic `A` with
  `P(√(A β · β), √((1 - A β)(1 - β))) = 0`, `0 < A β < 1` for small `β > 0`, and
  `A β / β²⁹ → 1 / (K² 2³⁰)`.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace Guillera1103.RussellCusp

/-! ### Real-analytic implicit function theorem in two real variables -/

private theorem exists_analytic_implicit (F : ℝ × ℝ → ℝ) {t₀ y₀ c : ℝ}
    (hF : AnalyticAt ℝ F (t₀, y₀)) (h0 : F (t₀, y₀) = 0)
    (hd : HasDerivAt (fun y => F (t₀, y)) c y₀) (hc : c ≠ 0) :
    ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ t₀ ∧ φ t₀ = y₀ ∧ ∀ᶠ t in 𝓝 t₀, F (t, φ t) = 0 := by
  have cdf : ContDiffAt ℝ ω F (t₀, y₀) := hF.contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hfd : HasFDerivAt F (fderiv ℝ F (t₀, y₀)) (t₀, y₀) := hF.differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun y : ℝ => ((t₀, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) y₀ :=
    (hasDerivAt_const y₀ t₀).prodMk (hasDerivAt_id y₀)
  have hcomp := hfd.comp_hasDerivAt y₀ hpath
  have hval : fderiv ℝ F (t₀, y₀) ((0 : ℝ), (1 : ℝ)) = c := hcomp.unique hd
  have if₂ : (fderiv ℝ F (t₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc), ?_⟩
    ext
    simp [hval]
  refine ⟨cdf.implicitFunction pn if₂, (cdf.contDiffAt_implicitFunction pn if₂).analyticAt,
    cdf.implicitFunction_apply_self pn if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction pn if₂] with t ht
  rw [ht, h0]

/-! ### The cusp germ from a splitting `P = (v - 1)¹⁵ + u R` -/

section Germ

variable (P R : ℝ → ℝ → ℝ)

/-- The divided equation `P(t¹⁵ h, 1 - t) / t¹⁵`. -/
def Qdiv (p : ℝ × ℝ) : ℝ := -1 + p.2 * R (p.1 ^ 15 * p.2) (1 - p.1)

private theorem P_param (hsplit : ∀ u v, P u v = (v - 1) ^ 15 + u * R u v) (t h : ℝ) :
    P (t ^ 15 * h) (1 - t) = t ^ 15 * Qdiv R (t, h) := by
  rw [hsplit]; simp only [Qdiv]; ring

/-- Data of the analytic cusp germ in the regular parameter `t = 1 - v`. -/
structure CuspData (K : ℝ) where
  /-- `u = t¹⁵ h(t)`. -/
  h : ℝ → ℝ
  /-- `β = t b(t)`. -/
  b : ℝ → ℝ
  h_an : AnalyticAt ℝ h 0
  b_an : AnalyticAt ℝ b 0
  h_zero : h 0 = K⁻¹
  b_zero : b 0 = 2
  eq_h : ∀ᶠ t in 𝓝 0, Qdiv R (t, h t) = 0
  eq_b : ∀ᶠ t in 𝓝 0,
    b t ^ 2 - (2 - t + t ^ 29 * h t ^ 2) * b t + t ^ 28 * h t ^ 2 = 0

theorem exists_cuspData (hR : ∀ q : ℝ × ℝ, AnalyticAt ℝ (fun p : ℝ × ℝ => R p.1 p.2) q)
    {K : ℝ} (hK : R 0 1 = K) (hK0 : K ≠ 0) : Nonempty (CuspData R K) := by
  -- the equation for `h`
  have hQ : AnalyticAt ℝ (Qdiv R) (0, K⁻¹) := by
    have hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) ((0 : ℝ), K⁻¹) := analyticAt_fst
    have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) ((0 : ℝ), K⁻¹) := analyticAt_snd
    have hg : AnalyticAt ℝ (fun p : ℝ × ℝ => ((p.1 ^ 15 * p.2, 1 - p.1) : ℝ × ℝ)) (0, K⁻¹) :=
      ((hf.pow 15).mul hs).prod (analyticAt_const.sub hf)
    have h1 := (hR _).comp hg
    unfold Qdiv
    exact analyticAt_const.add (analyticAt_snd.mul h1)
  have hQfun : (fun y => Qdiv R (0, y)) = fun y => -1 + y * K := by
    funext y; simp [Qdiv, hK]
  have hQd : HasDerivAt (fun y => Qdiv R (0, y)) K K⁻¹ := by
    rw [hQfun]
    simpa using ((hasDerivAt_id K⁻¹).mul_const K).const_add (-1)
  have hQ0 : Qdiv R (0, K⁻¹) = 0 := by simp [Qdiv, hK, hK0]
  obtain ⟨h, h_an, h_zero, eq_h⟩ := exists_analytic_implicit (Qdiv R) hQ hQ0 hQd hK0
  -- the equation for `b`
  set Fb : ℝ × ℝ → ℝ := fun p =>
    p.2 ^ 2 - (2 - p.1 + p.1 ^ 29 * h p.1 ^ 2) * p.2 + p.1 ^ 28 * h p.1 ^ 2 with hFb
  have hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) ((0 : ℝ), (2 : ℝ)) := analyticAt_fst
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) ((0 : ℝ), (2 : ℝ)) := analyticAt_snd
  have hh1 : AnalyticAt ℝ (fun p : ℝ × ℝ => h p.1) ((0 : ℝ), (2 : ℝ)) :=
    AnalyticAt.comp (g := h) (f := fun p : ℝ × ℝ => p.1) (x := ((0 : ℝ), (2 : ℝ))) h_an hf
  have hFban : AnalyticAt ℝ Fb (0, 2) := by
    simp only [hFb]
    exact ((hs.pow 2).sub ((analyticAt_const.sub hf |>.add ((hf.pow 29).mul (hh1.pow 2))).mul
      hs)).add ((hf.pow 28).mul (hh1.pow 2))
  have hFbfun : (fun y => Fb (0, y)) = fun y => y ^ 2 - 2 * y := by
    funext y; simp [hFb]
  have hFbd : HasDerivAt (fun y => Fb (0, y)) 2 2 := by
    rw [hFbfun]
    have := ((hasDerivAt_pow 2 (2 : ℝ)).fun_sub ((hasDerivAt_id' (2 : ℝ)).const_mul 2))
    convert this using 1; norm_num
  have hFb0 : Fb (0, 2) = 0 := by simp [hFb]; norm_num
  obtain ⟨b, b_an, b_zero, eq_b⟩ := exists_analytic_implicit Fb hFban hFb0 hFbd two_ne_zero
  exact ⟨⟨h, b, h_an, b_an, h_zero, b_zero, eq_h, eq_b⟩⟩

/-- The germ in the regular parameter `t`: the curve point, the Russell-form identities and the
closed form `b = (s + √(s² - 4 t²⁸ h²)) / 2`. -/
theorem CuspData.eventually_param (hsplit : ∀ u v, P u v = (v - 1) ^ 15 + u * R u v) {K : ℝ}
    (D : CuspData R K) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      P (t ^ 15 * D.h t) (1 - t) = 0 ∧
      (t ^ 29 * D.h t ^ 2 / D.b t) * (t * D.b t) = (t ^ 15 * D.h t) ^ 2 ∧
      (1 - t ^ 29 * D.h t ^ 2 / D.b t) * (1 - t * D.b t) = (1 - t) ^ 2 ∧
      D.b t = ((2 - t + t ^ 29 * D.h t ^ 2) +
        √((2 - t + t ^ 29 * D.h t ^ 2) ^ 2 - 4 * t ^ 28 * D.h t ^ 2)) / 2 := by
  have hcont : ContinuousAt (fun t => 2 * D.b t - (2 - t + t ^ 29 * D.h t ^ 2)) 0 :=
    (((analyticAt_const.mul D.b_an).sub ((analyticAt_const.sub analyticAt_id).add
      ((analyticAt_id.pow 29).mul (D.h_an.pow 2)))).continuousAt)
  have hpos2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 2 * D.b t - (2 - t + t ^ 29 * D.h t ^ 2) :=
    hcont.eventually (lt_mem_nhds (by simp [D.b_zero]))
  have bpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D.b t :=
    D.b_an.continuousAt.eventually (lt_mem_nhds (by rw [D.b_zero]; norm_num))
  filter_upwards [D.eq_h, D.eq_b, hpos2, bpos] with t hQ hB h2 hb
  have hbne : D.b t ≠ 0 := hb.ne'
  refine ⟨by rw [P_param P R hsplit, hQ, mul_zero], by field_simp, ?_, ?_⟩
  · field_simp
    linear_combination (-t) * hB
  · have hsq : (2 - t + t ^ 29 * D.h t ^ 2) ^ 2 - 4 * t ^ 28 * D.h t ^ 2 =
        (2 * D.b t - (2 - t + t ^ 29 * D.h t ^ 2)) ^ 2 := by linear_combination (-4) * hB
    rw [hsq, Real.sqrt_sq h2.le]
    ring

/-- **Generic cusp germ.** -/
theorem cusp_germ_of_split (hsplit : ∀ u v, P u v = (v - 1) ^ 15 + u * R u v)
    (hR : ∀ q : ℝ × ℝ, AnalyticAt ℝ (fun p : ℝ × ℝ => R p.1 p.2) q)
    {K : ℝ} (hK : R 0 1 = K) (hKpos : 0 < K) :
    ∃ A : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ A 0 = 0 ∧
      (∀ᶠ β in 𝓝[>] (0 : ℝ),
        P (√(A β * β)) (√((1 - A β) * (1 - β))) = 0 ∧ 0 < A β ∧ A β < 1) ∧
      Tendsto (fun β => A β / β ^ 29) (𝓝[>] 0) (𝓝 ((K ^ 2 * 2 ^ 30)⁻¹)) := by
  obtain ⟨D⟩ := exists_cuspData R hR hK hKpos.ne'
  obtain ⟨h, b, h_an, b_an, h_zero, b_zero, eq_h, eq_b⟩ := D
  -- `β(t) = t b(t)` and its local inverse
  set bet : ℝ → ℝ := fun t => t * b t with hbet
  have bet_an : AnalyticAt ℝ bet 0 := analyticAt_id.mul b_an
  have bet_d : HasDerivAt bet 2 0 := by
    have := (hasDerivAt_id' (0 : ℝ)).fun_mul b_an.differentiableAt.hasDerivAt
    convert this using 1
    simp [b_zero]
  have bet_deriv : deriv bet 0 ≠ 0 := by rw [bet_d.deriv]; norm_num
  have bet0 : bet 0 = 0 := by simp [hbet]
  set τ := bet_an.hasStrictDerivAt.localInverse _ _ _ bet_deriv with hτ
  have τ_an : AnalyticAt ℝ τ 0 := by
    have := bet_an.analyticAt_localInverse bet_deriv
    rwa [bet0] at this
  have τ_right : ∀ᶠ y in 𝓝 0, bet (τ y) = y := by
    have := bet_an.hasStrictDerivAt.eventually_right_inverse bet_deriv
    rwa [bet0] at this
  have τ0 : τ 0 = 0 := by
    have := (bet_an.hasStrictDerivAt.eventually_left_inverse bet_deriv).self_of_nhds
    rwa [bet0] at this
  have τ_tend : Tendsto τ (𝓝 0) (𝓝 0) := by
    have := τ_an.continuousAt.tendsto; rwa [τ0] at this
  -- `α(t) = t²⁹ h² / b` and `A = α ∘ τ`
  set al : ℝ → ℝ := fun t => t ^ 29 * h t ^ 2 / b t with hal
  have b0ne : b 0 ≠ 0 := by rw [b_zero]; norm_num
  have al_an : AnalyticAt ℝ al 0 := by
    simp only [hal]
    exact ((analyticAt_id.pow 29).mul (h_an.pow 2)).div b_an b0ne
  refine ⟨fun y => al (τ y), ?_, ?_, ?_, ?_⟩
  · have := al_an
    rw [← τ0] at this
    exact this.comp τ_an
  · simp [hal, τ0]
  · -- good behaviour near `t = 0`
    have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < h t := by
      have := h_an.continuousAt.eventually (lt_mem_nhds (a := 0) (b := h 0) ?_)
      · exact this
      · rw [h_zero]; positivity
    have bpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < b t := by
      exact b_an.continuousAt.eventually (lt_mem_nhds (by rw [b_zero]; norm_num))
    have tlt : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := Iio_mem_nhds one_pos
    have good := (eq_h.and (eq_b.and (hpos.and (bpos.and tlt))))
    have goodτ := τ_tend.eventually good
    have Asmall : ∀ᶠ y in 𝓝 (0 : ℝ), al (τ y) < 1 := by
      have hc : ContinuousAt (fun y => al (τ y)) 0 := by
        have := al_an; rw [← τ0] at this; exact (this.comp τ_an).continuousAt
      have h00 : al (τ 0) = 0 := by simp [hal, τ0]
      exact hc.eventually (gt_mem_nhds (show al (τ 0) < 1 by rw [h00]; exact one_pos))
    filter_upwards [nhdsWithin_le_nhds goodτ, nhdsWithin_le_nhds τ_right,
      nhdsWithin_le_nhds Asmall, self_mem_nhdsWithin] with y hg hr hA hy
    obtain ⟨hQ, hB, hh, hb, ht1⟩ := hg
    set t := τ y with ht
    have hy' : (0 : ℝ) < y := hy
    have hyt : y = t * b t := hr.symm
    have tpos : 0 < t := by
      rw [hyt] at hy'; exact pos_of_mul_pos_left hy' hb.le
    have hbne : b t ≠ 0 := hb.ne'
    have e1 : al t * y = (t ^ 15 * h t) ^ 2 := by
      rw [hyt]; simp only [hal]; field_simp
    have e2 : (1 - al t) * (1 - y) = (1 - t) ^ 2 := by
      rw [hyt]; simp only [hal]; field_simp
      linear_combination (-t) * hB
    refine ⟨?_, ?_, hA⟩
    · rw [e1, e2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by linarith), P_param P R hsplit,
        hQ, mul_zero]
    · simp only [hal]; positivity
  · -- the limit `A β / β²⁹ → 1/(K² 2³⁰)`
    set g : ℝ → ℝ := fun t => h t ^ 2 / b t ^ 30 with hg
    have g_cont : ContinuousAt g 0 := by
      simp only [hg]
      exact ((h_an.pow 2).div (b_an.pow 30) (pow_ne_zero _ b0ne)).continuousAt
    have g0 : g 0 = (K ^ 2 * 2 ^ 30)⁻¹ := by
      simp only [hg, h_zero, b_zero]; field_simp
    have hlim : Tendsto (fun y => g (τ y)) (𝓝[>] 0) (𝓝 ((K ^ 2 * 2 ^ 30)⁻¹)) := by
      rw [← g0]
      have := g_cont.tendsto.comp τ_tend
      exact this.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    have bpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < b t :=
      b_an.continuousAt.eventually (lt_mem_nhds (by rw [b_zero]; norm_num))
    filter_upwards [nhdsWithin_le_nhds (τ_tend.eventually bpos), nhdsWithin_le_nhds τ_right,
      self_mem_nhdsWithin] with y hb hr hy
    have hy' : (0 : ℝ) < y := hy
    set t := τ y
    have hyt : y = t * b t := hr.symm
    have tpos : 0 < t := by
      rw [hyt] at hy'; exact pos_of_mul_pos_left hy' hb.le
    rw [hyt]
    simp only [hg, hal]
    field_simp

end Germ

end Guillera1103.RussellCusp
