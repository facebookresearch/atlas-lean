/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.C1Base
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FactSixTwo
public import MathlibExt.GameTheory.MechanismDesign.OddsCurve.Monopoly

/-! # One DIMINISH process on an actual buyer, and Lemma 20 for it

A buyer is a continuous concave revenue curve `r` with `r 0 = 0` and its actual value law
`valueLaw r`. Its odds `Y = odds r` (`OddsCurve`) are convex on the prices `(0, ū)` where the
left CDF is below `1`. DIMINISH (Algorithm 3 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763)
with step `∆` maps them to `Ȳ(p) = p Y(p) / (d p - c Y(p))`, `d = e^{-∆}`, `c = 1 - d`, and the
new buyer is the curve `r̄ = curveOfOdds ū Ȳ` whose value law has odds `Ȳ` on `(0, ū)`
(`OddsCurve.OddsData`).

`diminishBuyer_data` proves the new-curve structural invariants of `lemma20_E1_curves_full`:
concavity and continuity (Lemma 18), `r̄ 0 = 0`, maximizer `q̄ = 1/(1 + Ȳ(v))` with `r̄(q̄) = v q̄`
(Lemma 16.2), monopoly-quantile update `1 - q̄ = diminishCDF ∆ v (1 - q)`, constraint (C1) in
quantile form (Lemma 19), and virtual slopes at most `γ`. The pointwise and integral lower
comparison data on the new curve remain input hypotheses to `lemma20_E1_diminish` (discharged
in `DiminishLink`).

Hypotheses on the old buyer, which carry through the induction of SUBROUTINE: (C1) in quantile
form, a normalized affine segment `Y = p/λ` on `(0, v]` (Lemma 2.2), `v` strictly beating every
higher price below `ū`, `1 < v < ū ≤ γ`, the left CDF below `1` on `(0, ū)`, and the potential
above `∆` there (`d p - c Y(p) > 0`). The case `v = ū` (monopoly price at the top atom) is not
covered.
-/

@[expose] public section

open Real Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

/-- `curveOfOdds U` applied to the transformed function `p ↦ JQTopAtom.topOdds (1 - Real.exp
(-D)) (Real.exp (-D)) p (odds r p)`. Defined for all real inputs `r, D, U`; this definition
alone does not guarantee that the transformed function is the odds of a distribution. -/
noncomputable def diminishCurve (r : ℝ → ℝ) (D U : ℝ) : ℝ → ℝ :=
  curveOfOdds U fun p => JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p)

/-- A convex function on `(0, u)`, nonnegative, with limit `0` at `0`, is nondecreasing. -/
theorem monotoneOn_of_convexOn_tendsto_zero {u : ℝ} {Y : ℝ → ℝ} (hY : ConvexOn ℝ (Ioo 0 u) Y)
    (h0 : ∀ p ∈ Ioo 0 u, 0 ≤ Y p) (hlim : Tendsto Y (𝓝[>] 0) (𝓝 0)) :
    MonotoneOn Y (Ioo 0 u) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · exact le_rfl
  have key : ∀ ε ∈ Ioo 0 x, Y x ≤ Y ε + Y y := by
    intro ε hε
    have hεu : ε ∈ Ioo 0 u := ⟨hε.1, hε.2.trans hx.2⟩
    set t := (y - x) / (y - ε)
    have hyε : 0 < y - ε := by linarith [hε.2]
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hyε.le
    have ht1 : t ≤ 1 := by rw [div_le_one hyε]; linarith [hε.2]
    have hpt : t • ε + (1 - t) • y = x := by
      simp only [smul_eq_mul, t]; field_simp; ring
    have hc := hY.2 hεu hy ht0 (show (0 : ℝ) ≤ 1 - t by linarith) (show t + (1 - t) = 1 by ring)
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    nlinarith [h0 ε hεu, h0 y hy, mul_le_mul_of_nonneg_right ht1 (h0 ε hεu)]
  have hev : ∀ᶠ ε in 𝓝[>] 0, Y x ≤ Y ε + Y y := by
    filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε using key ε hε
  have := ge_of_tendsto (hlim.add_const (Y y)) hev
  simpa using this

/-- **(C1) in quantile form from antitone `g` on `[v, U]`.** Let `r` be concave on `[0, 1]` with
`r(0) ≥ 0`, `v ≥ 1`, `0 < q ≤ 1`, `r(q) = v * q`, `sellQuantile r v = q`, and price cap `r(x) ≤
x * U` on `[0, 1]`. If `g(p) = (p - 1) * sellQuantile r p` is antitone on `[v, U]`, then `1 ≤
rightSlope r u` for every `u ∈ (0, q)`. -/
theorem one_le_rightSlope_of_antitoneOn_Icc {r : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hr0 : 0 ≤ r 0) {v q U : ℝ} (hv : 1 ≤ v) (hq : q ∈ Ioc (0 : ℝ) 1) (hrq : r q = v * q)
    (hsv : sellQuantile r v = q) (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ x * U)
    (hg : AntitoneOn (fun p => (p - 1) * sellQuantile r p) (Icc v U)) {u : ℝ}
    (hu : u ∈ Ioo 0 q) : 1 ≤ rightSlope r u := by
  have hu1 : u < 1 := hu.2.trans_le hq.2
  set pu := r u / u with hpu
  have hpv : v ≤ pu := by
    have hmem : q ∈ sellSet r (r q / q) := ⟨⟨hq.1.le, hq.2⟩, by rw [div_mul_cancel₀ _ hq.1.ne']⟩
    have := (mem_sellSet_of_le hr hr0 hmem hu.1 hu.2.le).2
    rw [hrq, mul_div_assoc, div_self hq.1.ne', mul_one] at this
    rw [hpu, le_div_iff₀ hu.1]; linarith
  have hpU : pu ≤ U := by
    rw [hpu, div_le_iff₀ hu.1]; linarith [hcap u ⟨hu.1.le, hu1.le⟩]
  have hsu : u ≤ sellQuantile r pu :=
    le_csSup (bddAbove_sellSet pu) ⟨⟨hu.1.le, hu1.le⟩, by rw [hpu, div_mul_cancel₀ _ hu.1.ne']⟩
  have h1 : r u - u ≤ (pu - 1) * sellQuantile r pu := by
    have : r u - u = (pu - 1) * u := by rw [hpu, sub_mul, div_mul_cancel₀ _ hu.1.ne', one_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_left hsu (by linarith)
  have h2 := hg ⟨le_rfl, hpv.trans hpU⟩ ⟨hpv, hpU⟩ hpv
  simp only [hsv] at h2
  have hslope : 1 ≤ slope r u q := by
    rw [slope_def_field, le_div_iff₀ (by linarith [hu.2])]
    nlinarith
  exact hslope.trans (hr.slope_le_of_hasDerivWithinAt_Ioi ⟨hu.1.le, hu1.le⟩ ⟨hq.1.le, hq.2⟩ hu.2
    (SingleItemPricing.hasDerivWithinAt_rightSlope
      (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) ⟨hu.1, hu1⟩))

/-- If `x / (1 - x) = y > 0`, then `x < 1`. -/
private lemma lt_one_of_odds_pos {x y : ℝ} (h : x / (1 - x) = y) (hy : 0 < y) : x < 1 := by
  by_contra hx
  push Not at hx
  have : x / (1 - x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- `x / (1 - x) = y` with `x < 1` and `y ≥ 0` gives `x = y / (1 + y)`. -/
private lemma eq_div_one_add_of_odds {x y : ℝ} (hx : x < 1) (h : x / (1 - x) = y) :
    x = y / (1 + y) := by
  have h1 : 0 < 1 - x := by linarith
  rw [div_eq_iff h1.ne'] at h
  have h2 : 1 + y ≠ 0 := by
    intro h3
    have : y = -1 := by linarith
    subst this
    nlinarith
  rw [eq_div_iff h2]
  linarith

/-- **(C1) for a curve built from `OddsData U Y`.** Given `h : OddsData U Y`, `1 < v < U`,
maximality `p / (1 + Y p) ≤ v / (1 + Y v)` for `p ∈ (0, U)`, and antitonicity of `g(p) = (p - 1)
* sellQuantile (curveOfOdds U Y) p` on `[v, U)`, every `u ∈ (0, 1 / (1 + Y v))` satisfies `1 ≤
rightSlope (curveOfOdds U Y) u`. -/
theorem one_le_rightSlope_curveOfOdds {U v : ℝ} {Y : ℝ → ℝ} (h : OddsData U Y) (hv1 : 1 < v)
    (hvU : v < U) (hmaxo : ∀ p ∈ Ioo 0 U, p / (1 + Y p) ≤ v / (1 + Y v))
    (hg : AntitoneOn (fun p => (p - 1) * sellQuantile (curveOfOdds U Y) p) (Ico v U)) :
    ∀ u ∈ Ioo 0 (1 / (1 + Y v)), 1 ≤ rightSlope (curveOfOdds U Y) u := by
  have hv0 : 0 < v := by linarith
  obtain ⟨hqb, -, hrv⟩ := h.curve_max_of_odds ⟨hv0, hvU.le⟩ hmaxo (fun h' => absurd h' hvU.ne)
  set S : ℝ → ℝ := sellQuantile (curveOfOdds U Y) with hS
  -- extend to `[v, U]` through the top atom
  have hcap : ∀ x ∈ Icc (0 : ℝ) 1, (curveOfOdds U Y) x ≤ x * U := fun x hx => h.curve_le_mul hx
  have hgnew : AntitoneOn (fun p => (p - 1) * S p) (Icc v U) := by
    intro x hx y hy hxy
    simp only
    rcases eq_or_lt_of_le hy.2 with hyU | hyU
    · rcases eq_or_lt_of_le hx.2 with hxU | hxU
      · rw [hxU, hyU]
      -- `x < U = y`: compare with prices `p ∈ (x, U)` and let `p → U`
      rw [hyU]
      have hgx0 : 0 ≤ (x - 1) * S x :=
        mul_nonneg (by linarith [hx.1]) (sellQuantile_mem h.continuousOn_curve
          h.curve_zero.ge x).1.1
      have hbound : ∀ p ∈ Ioo x U, (U - 1) * S U ≤
          (U - 1) / (p - 1) * ((x - 1) * S x) := by
        intro p hp
        have hp1 : 1 < p := lt_of_le_of_lt (hv1.le.trans hx.1) hp.1
        have hsU : S U ≤ S p :=
          sellQuantile_antitone h.curve_zero.ge hp.2.le
        have hgp := hg ⟨hx.1, hxU⟩ ⟨hx.1.trans hp.1.le, hp.2⟩ hp.1.le
        simp only at hgp
        have e : (U - 1) / (p - 1) * ((p - 1) * S p) =
            (U - 1) * S p := by field_simp
        calc (U - 1) * S U ≤ (U - 1) * S p :=
              mul_le_mul_of_nonneg_left hsU (by linarith)
          _ = (U - 1) / (p - 1) * ((p - 1) * S p) := e.symm
          _ ≤ (U - 1) / (p - 1) * ((x - 1) * S x) :=
              mul_le_mul_of_nonneg_left hgp (div_nonneg (by linarith) (by linarith))
      have hlimit : Tendsto (fun p => (U - 1) / (p - 1) * ((x - 1) * S x))
          (𝓝[<] U) (𝓝 ((U - 1) / (U - 1) * ((x - 1) * S x))) := by
        have hc' : ContinuousAt (fun p => (U - 1) / (p - 1) * ((x - 1) * S x)) U :=
          ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
            (by linarith : U - 1 ≠ 0)).mul continuousAt_const)
        exact hc'.tendsto.mono_left nhdsWithin_le_nhds
      rw [div_self (by linarith : U - 1 ≠ 0), one_mul] at hlimit
      have : (𝓝[<] U).NeBot := inferInstance
      refine ge_of_tendsto hlimit ?_
      filter_upwards [Ioo_mem_nhdsLT hxU] with p hp using hbound p hp
    · exact hg ⟨hx.1, lt_of_le_of_lt hxy hyU⟩ ⟨hy.1, hyU⟩ hxy
  have hqb_pos : 0 < 1 / (1 + Y v) := div_pos one_pos (by linarith [h.nonneg v ⟨hv0, hvU⟩])
  have hsvb : S v = 1 / (1 + Y v) := h.sellQuantile_curve ⟨hv0, hvU⟩
  exact fun u hu => one_le_rightSlope_of_antitoneOn_Icc h.concaveOn_curve h.curve_zero.ge
    hv1.le ⟨hqb_pos, hqb.2⟩ hrv hsvb hcap hgnew hu

/-- **New-curve structural invariants for one DIMINISH step.** Given `r` concave and continuous
on `[0, 1]` with `r(0) = 0`, `1 < v < U ≤ γ`, `lam > 0`, `D ≥ 0`, `exp (-D) * lam - (1 - exp
(-D)) > 0`, `(valueLaw r).real (Iio p) < 1` on `(0, U)`, linear odds `odds r p = p / lam` on
`(0, v]`, strict monopoly `p / (1 + odds r p) < v / (1 + v / lam)` on `(v, U)`, positive
denominator `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, and (C1) on `(0,
sellQuantile r v)`, put `d = exp (-D)` and `Yb(p) = JQTopAtom.topOdds (1 - d) d p (odds r p)`.
Then `rb = curveOfOdds U Yb` satisfies concavity, continuity, `rb 0 = 0`, maximizer `qb = 1 / (1
+ Yb v) ∈ [0, 1]` with `rb qb = v * qb`, `1 - qb = diminishCDF D v (1 - sellQuantile r v)`, (C1)
on `(0, qb)`, and `rightSlope rb u ≤ γ` on `(0, 1)`. The pointwise and integral lower comparison
hypotheses on `rb` remain inputs to `lemma20_E1_diminish`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.3–5.5 (Algorithm 3
DIMINISH, Lemmas 16.2, 18, 19; this bundled curve invariant lemma is derived here). -/
theorem diminishBuyer_data {r : ℝ → ℝ} {lam v U γ D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv1 : 1 < v) (hvU : v < U) (hUγ : U ≤ γ) (hlam : 0 < lam) (hD0 : 0 ≤ D)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v U, p / (1 + odds r p) < v / (1 + v / lam))
    (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u) :
    let Yb := fun p => JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p)
    let rb := curveOfOdds U Yb
    let qb := 1 / (1 + Yb v)
    ConcaveOn ℝ (Icc 0 1) rb ∧ ContinuousOn rb (Icc 0 1) ∧ rb 0 = 0 ∧
      qb ∈ Icc (0 : ℝ) 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, rb x ≤ rb qb) ∧ rb qb = v * qb ∧
      1 - qb = diminishCDF D v (1 - sellQuantile r v) ∧
      (∀ u ∈ Ioo 0 qb, 1 ≤ rightSlope rb u) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, rightSlope rb u ≤ γ) := by
  intro Yb rb qb
  set d := Real.exp (-D) with hdd
  set c := 1 - d with hcc
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcd : c + d = 1 := by ring
  have hU : 0 < U := by linarith
  have hv0 : 0 < v := by linarith
  have hr0' : 0 ≤ r 0 := hr0.ge
  -- the old odds on `(0, U)`
  obtain ⟨hYconv, hYmono, hYeq⟩ := OddsCurve.odds_convexOn_Ioo hr hc hr0' hF
  have hYnn : ∀ p, 0 ≤ odds r p := OddsCurve.odds_nonneg hr hc hr0'
  -- the new odds
  have hYb_lin : ∀ p ∈ Ioc 0 v, Yb p = p / (d * lam - c) := fun p hp => by
    simp only [Yb]; rw [hlin p hp]; exact topOdds_linear hp.1 hlam hl
  have hYb_nn : ∀ p ∈ Ioo 0 U, 0 ≤ Yb p := fun p hp => by
    simp only [Yb, JQTopAtom.topOdds]
    exact div_nonneg (mul_nonneg hp.1.le (hYnn p)) (hpot p hp).le
  have hYb_conv : ConvexOn ℝ (Ioo 0 U) Yb :=
    convexOn_topOdds hc0 hd0.le isOpen_Ioo (fun p hp => hp.1) hYconv hpot
  have hYb_lim : Tendsto Yb (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ => p / (d * lam - c)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun p : ℝ => p / (d * lam - c)) (𝓝 0) (𝓝 (0 / (d * lam - c))) :=
        (continuous_id.div_const _).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hv0] with p hp using (hYb_lin p hp).symm
  have hOD : OddsData U Yb := ⟨hU, hYb_nn,
    monotoneOn_of_convexOn_tendsto_zero hYb_conv hYb_nn hYb_lim, hYb_conv, hYb_lim⟩
  -- monopoly price `v` for the new odds
  have hYbv : Yb v = v / (d * lam - c) := hYb_lin v ⟨hv0, le_rfl⟩
  have hmax_odds : ∀ p ∈ Ioo 0 U, p / (1 + Yb p) ≤ v / (1 + Yb v) := by
    intro p hp
    rw [hYbv]
    rcases le_or_gt p v with hpv | hpv
    · rw [hYb_lin p ⟨hp.1, hpv⟩]
      rw [div_le_div_iff₀ (add_pos one_pos (div_pos hp.1 hl)) (add_pos one_pos (div_pos hv0 hl))]
      have e1 : p * (1 + v / (d * lam - c)) = p + v * (p / (d * lam - c)) := by ring
      have e2 : v * (1 + p / (d * lam - c)) = v + v * (p / (d * lam - c)) := by ring
      rw [e1, e2]
      linarith
    · have hm := (diminish_monopoly hc0 hcd hlam hl hv0 hlin (fun p _ => hYnn p)).2 p hpv
        (hpot p hp) (hrev p ⟨hpv, hp.2⟩)
      exact hm.le
  obtain ⟨hqb, hmax, hrv⟩ := hOD.curve_max_of_odds ⟨hv0, hvU.le⟩ hmax_odds
    (fun h => absurd h hvU.ne)
  -- the old monopoly quantile and its update
  have hFv : (valueLaw r).real (Iio v) < 1 := hF v ⟨hv0, hvU⟩
  have hsv : (valueLaw r).real (Iio v) = 1 - sellQuantile r v := valueLaw_real_Iio hr hc hr0' v
  have hFv0 : 0 < (valueLaw r).real (Iio v) := by
    have h := hYeq v ⟨hv0, hvU⟩
    rw [hlin v ⟨hv0, le_rfl⟩] at h
    by_contra hneg
    push Not at hneg
    have : (valueLaw r).real (Iio v) / (1 - (valueLaw r).real (Iio v)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    rw [← h] at this
    have : 0 < v / lam := div_pos hv0 hlam
    linarith
  have hupd : 1 - qb = diminishCDF D v (1 - sellQuantile r v) := by
    rw [← hsv]
    set F := (valueLaw r).real (Iio v)
    have hden : 0 < d * v - c * (F / (1 - F)) := by
      have := hpot v ⟨hv0, hvU⟩
      rw [hYeq v ⟨hv0, hvU⟩] at this
      exact this
    have hodds := odds_diminishCDF hv0 hFv0 hFv hden
    rw [← hYeq v ⟨hv0, hvU⟩] at hodds
    have hlt : diminishCDF D v F < 1 :=
      lt_one_of_odds_pos hodds (show 0 < Yb v by rw [hYbv]; exact div_pos hv0 hl)
    have h : diminishCDF D v F = Yb v / (1 + Yb v) := eq_div_one_add_of_odds hlt hodds
    simp only [qb]
    rw [h]
    have : 1 + Yb v ≠ 0 := by linarith [hYb_nn v ⟨hv0, hvU⟩]
    field_simp
    ring
  -- the new sale probability on `(0, U)`
  have hs' : ∀ p ∈ Ioo 0 U, sellQuantile rb p = 1 / (1 + Yb p) := fun p hp =>
    hOD.sellQuantile_curve hp
  -- old `g` antitone above `v`
  have hq : sellQuantile r v ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨?_, (sellQuantile_mem hc hr0' v).1.2⟩
    linarith [hsv]
  have hrq : r (sellQuantile r v) = v * sellQuantile r v :=
    (mul_sellQuantile_eq hc hr0' (by linarith [hsv])).symm
  have hgold := antitoneOn_g_of_C1 hr hc hr0' hq hrq rfl hC1
  -- `diminishSale` is the new sale probability
  have hYpos : ∀ p ∈ Ioo 0 U, 0 < odds r p := by
    intro p hp
    rcases le_or_gt p v with hpv | hpv
    · rw [hlin p ⟨hp.1, hpv⟩]; exact div_pos hp.1 hlam
    · have := hYmono ⟨hv0, hvU⟩ hp hpv.le
      rw [hlin v ⟨hv0, le_rfl⟩] at this
      exact lt_of_lt_of_le (div_pos hv0 hlam) this
  have hsale : ∀ p ∈ Ioo 0 U, diminishSale D p (sellQuantile r p) = sellQuantile rb p := by
    intro p hp
    have hFeq : (valueLaw r).real (Iio p) = 1 - sellQuantile r p := valueLaw_real_Iio hr hc hr0' p
    have hF1 : 1 - sellQuantile r p < 1 := hFeq ▸ hF p hp
    have hYp : odds r p = (1 - sellQuantile r p) / (1 - (1 - sellQuantile r p)) := by
      rw [hYeq p hp, hFeq]
    have hpot' := hpot p hp
    have hYpp := hYpos p hp
    have hYbpos : 0 < Yb p := by
      simp only [Yb, JQTopAtom.topOdds]; exact div_pos (mul_pos hp.1 hYpp) hpot'
    rw [hs' p hp, diminishSale]
    generalize 1 - sellQuantile r p = F at hF1 hYp ⊢
    have hF0 : 0 < F := by
      by_contra hneg
      push Not at hneg
      have : F / (1 - F) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
      linarith
    have hden : 0 < d * p - c * (F / (1 - F)) := by rw [← hYp]; exact hpot'
    have hodds := odds_diminishCDF hp.1 hF0 hF1 hden
    rw [← hYp] at hodds
    have hlt : diminishCDF D p F < 1 := lt_one_of_odds_pos hodds hYbpos
    have h : diminishCDF D p F = Yb p / (1 + Yb p) := eq_div_one_add_of_odds hlt hodds
    rw [h]
    have : 1 + Yb p ≠ 0 := by linarith
    field_simp
    ring
  -- new `g` antitone on `[v, U)`
  have hS1 : Ico v U ⊆ Ioi 1 := fun p hp => lt_of_lt_of_le hv1 hp.1
  have hgnew_open : AntitoneOn (fun p => (p - 1) * sellQuantile rb p) (Ico v U) := by
    have hs0 : ∀ p ∈ Ico v U, 0 < sellQuantile r p := fun p hp => by
      have := hF p ⟨hv0.trans_le hp.1, hp.2⟩
      rw [valueLaw_real_Iio hr hc hr0' p] at this; linarith
    have hs1 : ∀ p ∈ Ico v U, sellQuantile r p < 1 := fun p hp =>
      lt_of_le_of_lt (sellQuantile_antitone hr0' hp.1) (by linarith [hsv, hFv0])
    have h := antitoneOn_diminishSale hD0 hS1 hs0 hs1
      (hgold.mono fun p hp => (hp.1 : v ≤ p))
    intro x hx y hy hxy
    have := h hx hy hxy
    simp only at this ⊢
    rwa [hsale x ⟨hv0.trans_le hx.1, hx.2⟩, hsale y ⟨hv0.trans_le hy.1, hy.2⟩] at this
  have hgnew_open' : AntitoneOn (fun p => (p - 1) * sellQuantile (curveOfOdds U Yb) p)
      (Ico v U) := hgnew_open
  have hC1b : ∀ u ∈ Ioo 0 qb, 1 ≤ rightSlope rb u :=
    one_le_rightSlope_curveOfOdds hOD hv1 hvU hmax_odds hgnew_open'
  have hcap : ∀ x ∈ Icc (0 : ℝ) 1, rb x ≤ x * U := fun x hx => hOD.curve_le_mul hx
  -- virtual values at most `γ`
  have htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope rb u ≤ γ := fun u hu =>
    (rightSlope_le_of_cap hOD.concaveOn_curve hOD.curve_zero.ge
      (fun x hx => by rw [mul_comm]; exact hcap x hx) hu).trans hUγ
  exact ⟨hOD.concaveOn_curve, hOD.continuousOn_curve, hOD.curve_zero, hqb, hmax, hrv, hupd,
    hC1b, htop⟩

/-- **Conditional (E1) inequality for one actual DIMINISH step.** Buyer `k` moves from
continuous concave `r` (`r(0) = 0`) to `diminishCurve r D U`. `diminishBuyer_data` supplies the
new-curve structural invariants, while the iteration data (`hvs` .. `hslack`), other-buyer data
(`hρ1` .. `hκ`), old-buyer invariants (`hmax`, `hC1`, `htop`, `hF`, `hlin`, `hrev`),
positive-denominator conditions (`hpot`, `hl`), support-top triple (`hu'` .. `hML4_u`), and
pointwise/integral lower comparison data on `diminishCurve r D U` (`hlower`) are taken as
hypotheses. Assume also `1 < v < U ≤ γ` and `lam > 0`. Put `rb = diminishCurve r D U`. With
`W(x) = ∏ i ∈ s, virtualCDF (ρ i) x`, the conclusion is `∫ x in γ'..γ, (exp (-Q x) - exp (-Q
γ')) ≤ ∫ x in 1..γ, W(x) * (virtualCDF r x * exp (-Q γ) - virtualCDF rb x * exp (-Q γ'))`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.5 (Lemma 20, inequality
(E1); this conditional curve formulation with explicit `hlower` witness input is derived here). -/
theorem lemma20_E1_diminish {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {r : ℝ → ℝ} {κ γs Ds δs vs γ γ' D v lam U u' φu Fu : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hslack : R γ + Real.log (1 + v * sellQuantile r v / (1 - sellQuantile r v)) ≤ R v - δs)
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hv1 : 1 < v) (hvU : v < U) (hUγ : U ≤ γ) (hlam : 0 < lam)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v U, p / (1 + odds r p) < v / (1 + v / lam))
    (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
    (hu' : 1 < u') (hu'γ' : u' ≤ γ') (hφu1 : 1 ≤ φu) (hφuu' : φu ≤ u')
    (hFu0 : 0 < Fu) (hFu1 : Fu ≤ 1) (hpot_u : pricingPotential (fun _ => Fu) u' ≤ D)
    (hML4_u : ∫ x in φu..γ, (1 - virtualCDF r x) ≤ (u' - φu) * (1 - Fu))
    (hlower : ∀ y ∈ Ico 1 φu,
      ∃ (p φ' Fp Fp' : ℝ),
        vs ≤ p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧ 0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x ∧
        (∀ x ∈ Ioo y φ', virtualCDF (diminishCurve r D U) x ≤ Fp') ∧
        ∫ x in φ'..γ, virtualCDF (diminishCurve r D U) x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        R γ + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - δs) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) -
          virtualCDF (diminishCurve r D U) x * Real.exp (-Q γ')) := by
  obtain ⟨hr', hc', hr0', hq'm, hmax', hrv', hupd, hC1', htop'⟩ :=
    diminishBuyer_data (lam := lam) hr hc hr0 hv1 hvU hUγ hlam hD0 hl hF hlin hrev hpot hC1
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hFv := hF v ⟨by linarith, hvU⟩
  rw [valueLaw_real_Iio hr hc hr0le] at hFv
  have hs1 : sellQuantile r v < 1 := by
    have hY := (OddsCurve.odds_convexOn_Ioo hr hc hr0le hF).2.2 v ⟨by linarith, hvU⟩
    rw [hlin v ⟨by linarith, le_rfl⟩, valueLaw_real_Iio hr hc hr0le] at hY
    by_contra hge
    push Not at hge
    have h1 : sellQuantile r v = 1 := le_antisymm (sellQuantile_mem hc hr0le v).1.2 hge
    rw [h1, sub_self, zero_div] at hY
    have : 0 < v / lam := div_pos (by linarith) hlam
    linarith
  have hq : sellQuantile r v ∈ Ico (0 : ℝ) 1 := ⟨(sellQuantile_mem hc hr0le v).1.1, hs1⟩
  have hrv : r (sellQuantile r v) = v * sellQuantile r v := (mul_sellQuantile_eq hc hr0le hs1).symm
  have hq' : 1 - 1 / (1 + JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) v (odds r v)) =
      diminishCDF D v (1 - sellQuantile r v) := hupd
  exact lemma20_E1_curves_full s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hD0 hDs hδ0 hδ1 hκ0 hκ1 hDs_def
    hslack hρ1 hqos hqs1 hκ hr hc hr0 hq hmax hrv hC1 htop hr' hc' hr0' hq'm hmax' hrv' hC1' htop'
    hq' hu' hu'γ' hφu1 hφuu' hFu0 hFu1 hpot_u hML4_u hlower

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
