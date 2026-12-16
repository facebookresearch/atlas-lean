/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishBuyer

/-! # The SUBROUTINE step interface: next-step invariants and the choice of `ū`

One DIMINISH step of SUBROUTINE (Algorithm 2 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763)
acts on a buyer whose odds `Y = odds r` satisfy, on the prices `(0, U)` where the left CDF is below
`1`: `Y` convex, the normalized segment `Y = p/λ` on `(0, v]`, and strict monopoly at `v`.

* **Strict decrease of the potential above `v`** (`strictAntiOn_div_odds`): `p/Y(p)` (so the
  potential `Ψ(p) = ln(1 + p/Y(p))`) is strictly decreasing on `[v, U)`, and equals `λ` on
  `(0, v]`. Strict monopoly gives `Y(p) > p/λ` above `v` (`lt_odds_of_rev`); convexity through the
  point `(v, v/λ)` does the rest. No flat part of the potential above `v` is possible.
* **The choice of `ū`** (`selectTop`): for a step `∆` with `e^{-∆}(1 + λ) > 1` (`∆ < Ψ(v)`, the
  positive-denominator case), `ū = sup {p ∈ [v, U) : e^{-∆}(1 + p/Y(p)) > 1}` satisfies `v ≤ ū ≤ U`,
  the potential bound `e^{-∆} p - (1 - e^{-∆}) Y(p) > 0` on `(0, ū)` (hypothesis `hpot` of
  `diminishBuyer_data` with `U := ū`), and `Ψ ≤ ∆` on `(ū, U)` (maximality, Lemma 37 below `U`).
* **Next-step invariants** (`diminishBuyer_next`): after the step, the new actual buyer
  `diminishCurve r ∆ ū` again has convex odds equal to `Ȳ` on `(0, ū)`, the normalized segment
  `p/λ̄` with `λ̄ = e^{-∆} λ - (1 - e^{-∆})` on `(0, v]`, strict monopoly at the same `v`, left CDF
  below `1` on `(0, ū)`, (C1), its maximizer, and prices at most `ū`.
-/

@[expose] public section

open Real Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw
open OddsCurve (odds curveOfOdds OddsData)

/-! ### Strict decrease of the potential above `v` -/

/-- For `lam > 0`, `0 < v < p`, `0 ≤ Y p`, and `p / (1 + Y p) < v / (1 + v / lam)`, `p / lam < Y
p`. -/
theorem lt_odds_of_rev {Y : ℝ → ℝ} {lam v p : ℝ} (hlam : 0 < lam) (hv : 0 < v) (hvp : v < p)
    (hY0 : 0 ≤ Y p) (hrev : p / (1 + Y p) < v / (1 + v / lam)) : p / lam < Y p := by
  have := (rev_lt_iff hv hlam (by linarith)).1 hrev
  have : 0 < (p - v) / v := div_pos (by linarith) hv
  linarith

/-- **Strict decrease of `p / Y(p)` on `[v, U)`.** For `lam > 0`, `0 < v < U`, `Y` convex on
`(0, U)` with `Y p = p / lam` on `(0, v]` and `p / lam < Y p` on `(v, U)`, `p ↦ p / Y p` is
strictly antitone on `[v, U)`. -/
theorem strictAntiOn_div_odds {Y : ℝ → ℝ} {lam v U : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hvU : v < U) (hY : ConvexOn ℝ (Ioo 0 U) Y) (hlin : ∀ p ∈ Ioc 0 v, Y p = p / lam)
    (hgt : ∀ p ∈ Ioo v U, p / lam < Y p) : StrictAntiOn (fun p => p / Y p) (Ico v U) := by
  have hYpos : ∀ p ∈ Ico v U, 0 < Y p := fun p hp => by
    rcases eq_or_lt_of_le hp.1 with h | h
    · rw [← h, hlin v ⟨hv, le_rfl⟩]; exact div_pos hv hlam
    · exact lt_trans (div_pos (hv.trans h) hlam) (hgt p ⟨h, hp.2⟩)
  intro x hx y hy hxy
  simp only
  have hy0 : 0 < y := hv.trans_le (hx.1.trans hxy.le)
  have hgty := hgt y ⟨hx.1.trans_lt hxy, hy.2⟩
  rw [div_lt_div_iff₀ (hYpos y hy) (hYpos x hx)]
  rcases eq_or_lt_of_le hx.1 with hxv | hxv
  · -- `x = v`: `Y(v) = v/λ`
    rw [← hxv, hlin v ⟨hv, le_rfl⟩]
    rw [div_lt_iff₀ hlam] at hgty
    have : y * (v / lam) = v * (y / lam) := by ring
    rw [this]
    rw [← hxv] at hxy
    have : y / lam < Y y := by rw [div_lt_iff₀ hlam]; exact hgty
    nlinarith
  · -- `v < x < y`: convexity through `(v, v/λ)`
    have hvx : v < x := hxv
    have hyv' : y - v ≠ 0 := by linarith
    have hc := hY.2 (show v ∈ Ioo 0 U from ⟨hv, hvU⟩) (show y ∈ Ioo 0 U from ⟨hy0, hy.2⟩)
      (show (0 : ℝ) ≤ (y - x) / (y - v) from div_nonneg (by linarith) (by linarith))
      (show (0 : ℝ) ≤ (x - v) / (y - v) from div_nonneg (by linarith) (by linarith))
      (show (y - x) / (y - v) + (x - v) / (y - v) = 1 by field_simp; ring)
    have hpt : ((y - x) / (y - v)) • v + ((x - v) / (y - v)) • y = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [hpt, hlin v ⟨hv, le_rfl⟩] at hc
    simp only [smul_eq_mul] at hc
    have hyv : 0 < y - v := by linarith
    rw [← mul_le_mul_iff_of_pos_right hyv] at hc
    have e1 : ((y - x) / (y - v) * (v / lam) + (x - v) / (y - v) * Y y) * (y - v) =
        (y - x) * (v / lam) + (x - v) * Y y := by field_simp
    rw [e1] at hc
    -- goal: `y * Y x < x * Y y`
    have h2 : y / lam < Y y := hgty
    have hmul : y * (Y x * (y - v)) ≤ y * ((y - x) * (v / lam) + (x - v) * Y y) :=
      mul_le_mul_of_nonneg_left hc hy0.le
    have key : y * ((y - x) * (v / lam) + (x - v) * Y y) - x * Y y * (y - v) =
        v * (y - x) * (y / lam - Y y) := by ring
    have : v * (y - x) * (y / lam - Y y) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hv (by linarith)) (by linarith)
    nlinarith

/-! ### The choice of `ū` -/

/-- The selected support top: `ū = sup {p ∈ [v, U) : d (1 + p/Y(p)) > 1}`. -/
noncomputable def selectTop (Y : ℝ → ℝ) (d v U : ℝ) : ℝ :=
  sSup {p ∈ Ico v U | 1 < d * (1 + p / Y p)}

/-- **Bounds on the selected cutoff and the transformed denominator.** For `lam > 0`, `0 < v <
U`, `Y` convex on `(0, U)` with `Y p = p / lam` on `(0, v]` and `p / lam < Y p` on `(v, U)`, `d
> 0`, and `1 < d * (1 + lam)`, `ū = selectTop Y d v U` satisfies `v ≤ ū ≤ U`, `0 < d * p - (1 -
d) * Y p` on `(0, ū)`, and `d * (1 + p / Y p) ≤ 1` on `(ū, U)`. -/
theorem selectTop_spec {Y : ℝ → ℝ} {lam v U d : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hvU : v < U) (hY : ConvexOn ℝ (Ioo 0 U) Y) (hlin : ∀ p ∈ Ioc 0 v, Y p = p / lam)
    (hgt : ∀ p ∈ Ioo v U, p / lam < Y p) (hd0 : 0 < d) (hl : 1 < d * (1 + lam)) :
    v ≤ selectTop Y d v U ∧ selectTop Y d v U ≤ U ∧
      (∀ p ∈ Ioo 0 (selectTop Y d v U), 0 < d * p - (1 - d) * Y p) ∧
      (∀ p ∈ Ioo (selectTop Y d v U) U, d * (1 + p / Y p) ≤ 1) := by
  set S := {p ∈ Ico v U | 1 < d * (1 + p / Y p)}
  have hvS : v ∈ S := ⟨⟨le_rfl, hvU⟩, by rw [hlin v ⟨hv, le_rfl⟩, div_div_cancel₀ hv.ne']; exact hl⟩
  have hbdd : BddAbove S := ⟨U, fun p hp => hp.1.2.le⟩
  have hne : S.Nonempty := ⟨v, hvS⟩
  have hanti := strictAntiOn_div_odds hlam hv hvU hY hlin hgt
  have hYpos : ∀ p ∈ Ioo 0 U, 0 < Y p := fun p hp => by
    rcases le_or_gt p v with h | h
    · rw [hlin p ⟨hp.1, h⟩]; exact div_pos hp.1 hlam
    · exact lt_trans (div_pos hp.1 hlam) (hgt p ⟨h, hp.2⟩)
  -- the potential bound is `d (1 + p/Y) > 1`
  have hconv : ∀ p ∈ Ioo 0 U, 1 < d * (1 + p / Y p) → 0 < d * p - (1 - d) * Y p := by
    intro p hp h
    have hYp := hYpos p hp
    have : d * p - (1 - d) * Y p = Y p * (d * (1 + p / Y p) - 1) := by field_simp; ring
    rw [this]; exact mul_pos hYp (by linarith)
  refine ⟨le_csSup hbdd hvS, csSup_le hne fun p hp => hp.1.2.le, fun p hp => ?_, fun p hp => ?_⟩
  · have hpU : p < U := hp.2.trans_le (csSup_le hne fun q hq => hq.1.2.le)
    refine hconv p ⟨hp.1, hpU⟩ ?_
    rcases le_or_gt p v with hpv | hpv
    · rw [hlin p ⟨hp.1, hpv⟩, div_div_cancel₀ hp.1.ne']; exact hl
    · obtain ⟨q, hqS, hpq⟩ := exists_lt_of_lt_csSup hne hp.2
      have := hanti ⟨hpv.le, hpU⟩ hqS.1 hpq
      simp only at this
      have : d * (1 + q / Y q) < d * (1 + p / Y p) := by nlinarith
      linarith [hqS.2]
  · by_contra h
    push Not at h
    have hpS : p ∈ S := ⟨⟨(le_csSup hbdd hvS).trans hp.1.le, hp.2⟩, h⟩
    exact absurd (le_csSup hbdd hpS) (not_le.2 hp.1)


/-- **Strict positive-denominator bound from the selection invariant.** Under the normalized
convex-odds hypotheses (`lam > 0`, `0 < v < U`, `Y` convex on `(0, U)`, `Y p = p / lam` on `(0,
v]`, `p / lam < Y p` on `(v, U)`), together with `v < ub ≤ U`, `d > 0`, and `1 ≤ d * (1 + q / Y
q)` on `[v, ub)`, every `p ∈ (0, ub)` satisfies `0 < d * p - (1 - d) * Y p`. -/
theorem hpot_of_selection {Y : ℝ → ℝ} {lam v U ub d : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hvU : v < U) (hY : ConvexOn ℝ (Ioo 0 U) Y) (hlin : ∀ p ∈ Ioc 0 v, Y p = p / lam)
    (hgt : ∀ p ∈ Ioo v U, p / lam < Y p) (hvub : v < ub) (hubU : ub ≤ U)
    (hsel : ∀ q ∈ Ico v ub, 1 ≤ d * (1 + q / Y q)) (hd0 : 0 < d) :
    ∀ p ∈ Ioo 0 ub, 0 < d * p - (1 - d) * Y p := by
  have hanti := strictAntiOn_div_odds hlam hv hvU hY hlin hgt
  have hYpos : ∀ p ∈ Ioo 0 U, 0 < Y p := fun p hp => by
    rcases le_or_gt p v with h | h
    · rw [hlin p ⟨hp.1, h⟩]; exact div_pos hp.1 hlam
    · exact lt_trans (div_pos hp.1 hlam) (hgt p ⟨h, hp.2⟩)
  -- strict at every point of `[v, ub)`
  have hstrict : ∀ p ∈ Ico v ub, 1 < d * (1 + p / Y p) := by
    intro p hp
    obtain ⟨q, hpq, hqub⟩ := exists_between hp.2
    have := hanti ⟨hp.1, hp.2.trans_le hubU⟩ ⟨hp.1.trans hpq.le, hqub.trans_le hubU⟩ hpq
    simp only at this
    have h2 := hsel q ⟨hp.1.trans hpq.le, hqub⟩
    nlinarith
  intro p hp
  have hpU : p < U := hp.2.trans_le hubU
  have hYp := hYpos p ⟨hp.1, hpU⟩
  have key : 1 < d * (1 + p / Y p) := by
    rcases le_or_gt p v with hpv | hpv
    · have := hstrict v ⟨le_rfl, hvub⟩
      rw [hlin v ⟨hv, le_rfl⟩, div_div_cancel₀ hv.ne'] at this
      rwa [hlin p ⟨hp.1, hpv⟩, div_div_cancel₀ hp.1.ne']
    · exact hstrict p ⟨hpv.le, hp.2⟩
  have : d * p - (1 - d) * Y p = Y p * (d * (1 + p / Y p) - 1) := by field_simp; ring
  rw [this]; exact mul_pos hYp (by linarith)

/-- **Selection invariant from equality at an interior cutoff.** Under the normalized
convex-odds hypotheses (`lam > 0`, `0 < v < U`, `Y` convex on `(0, U)`, `Y p = p / lam` on `(0,
v]`, `p / lam < Y p` on `(v, U)`), if `ub ∈ (v, U)`, `d > 0`, and `d * (1 + ub / Y ub) = 1`,
then `1 ≤ d * (1 + q / Y q)` for every `q ∈ [v, ub)`. -/
theorem selection_of_eq {Y : ℝ → ℝ} {lam v U ub d : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hvU : v < U) (hY : ConvexOn ℝ (Ioo 0 U) Y) (hlin : ∀ p ∈ Ioc 0 v, Y p = p / lam)
    (hgt : ∀ p ∈ Ioo v U, p / lam < Y p) (hub : ub ∈ Ioo v U) (hd0 : 0 < d)
    (heq : d * (1 + ub / Y ub) = 1) : ∀ q ∈ Ico v ub, 1 ≤ d * (1 + q / Y q) := by
  have hanti := strictAntiOn_div_odds hlam hv hvU hY hlin hgt
  intro q hq
  have := hanti ⟨hq.1, hq.2.trans hub.2⟩ ⟨hub.1.le, hub.2⟩ hq.2
  simp only at this
  nlinarith

/-! ### Next-step invariants -/

/-- Given `h : OddsData U Y` and `p ∈ (0, U)`, `odds (curveOfOdds U Y) p = Y p`. -/
theorem odds_curveOfOdds {U : ℝ} {Y : ℝ → ℝ} (h : OddsData U Y) {p : ℝ} (hp : p ∈ Ioo 0 U) :
    odds (curveOfOdds U Y) p = Y p := by
  have hs := h.sellQuantile_curve hp
  have hY := h.nonneg p hp
  rw [OddsCurve.odds_eq h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge
    (by rw [hs]; positivity), hs]
  field_simp
  ring

/-- **Next-step invariants.** Under the hypotheses of `diminishBuyer_data`, the new actual buyer
`r̄ = diminishCurve r ∆ U` satisfies the old-buyer hypotheses of the next step with
`λ̄ = e^{-∆} λ - (1 - e^{-∆})`, the same monopoly price `v`, and the same `U`: convex odds on
`(0, U)`, `odds r̄ = p/λ̄` on `(0, v]`, strict monopoly on `(v, U)`, left CDF below `1` on `(0, U)`,
(C1) below `s̄(v)`, the maximizer `s̄(v)`, and prices at most `U`. -/
theorem diminishBuyer_next {r : ℝ → ℝ} {lam v U γ D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv1 : 1 < v) (hvU : v < U) (hUγ : U ≤ γ) (hlam : 0 < lam) (hD0 : 0 ≤ D)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v U, p / (1 + odds r p) < v / (1 + v / lam))
    (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u) :
    let rb := diminishCurve r D U
    let lamb := Real.exp (-D) * lam - (1 - Real.exp (-D))
    ConcaveOn ℝ (Icc 0 1) rb ∧ ContinuousOn rb (Icc 0 1) ∧ rb 0 = 0 ∧
      ConvexOn ℝ (Ioo 0 U) (odds rb) ∧
      (∀ p ∈ Ioc 0 v, odds rb p = p / lamb) ∧
      (∀ p ∈ Ioo v U, p / (1 + odds rb p) < v / (1 + v / lamb)) ∧
      (∀ p ∈ Ioo 0 U, (valueLaw rb).real (Iio p) < 1) ∧
      (∀ u ∈ Ioo 0 (sellQuantile rb v), 1 ≤ rightSlope rb u) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, rb x ≤ rb (sellQuantile rb v)) ∧
      rb (sellQuantile rb v) = v * sellQuantile rb v ∧
      (∀ x ∈ Icc (0 : ℝ) 1, rb x ≤ x * U) := by
  intro rb lamb
  obtain ⟨hr', hc', hr0', hqb, hmax', hrv', -, hC1', -⟩ :=
    diminishBuyer_data (lam := lam) hr hc hr0 hv1 hvU hUγ hlam hD0 hl hF hlin hrev hpot hC1
  set d := Real.exp (-D) with hdd
  set c := 1 - d with hcc
  set Yb := fun p => JQTopAtom.topOdds c d p (odds r p) with hYb
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcd : c + d = 1 := by ring
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  obtain ⟨hYconv, -, hYeq⟩ := OddsCurve.odds_convexOn_Ioo hr hc hr0le hF
  have hYnn : ∀ p, 0 ≤ odds r p := OddsCurve.odds_nonneg hr hc hr0le
  have hYb_lin : ∀ p ∈ Ioc 0 v, Yb p = p / lamb := fun p hp => by
    simp only [Yb]; rw [hlin p hp]; exact topOdds_linear hp.1 hlam hl
  have hYb_nn : ∀ p ∈ Ioo 0 U, 0 ≤ Yb p := fun p hp => by
    simp only [Yb, JQTopAtom.topOdds]
    exact div_nonneg (mul_nonneg hp.1.le (hYnn p)) (hpot p hp).le
  have hYb_conv : ConvexOn ℝ (Ioo 0 U) Yb :=
    convexOn_topOdds hc0 hd0.le isOpen_Ioo (fun p hp => hp.1) hYconv hpot
  have hYb_lim : Tendsto Yb (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ => p / lamb) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun p : ℝ => p / lamb) (𝓝 0) (𝓝 (0 / lamb)) :=
        (continuous_id.div_const _).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hv0] with p hp using (hYb_lin p hp).symm
  have hOD : OddsData U Yb := ⟨by linarith, hYb_nn,
    monotoneOn_of_convexOn_tendsto_zero hYb_conv hYb_nn hYb_lim, hYb_conv, hYb_lim⟩
  have hodds : ∀ p ∈ Ioo 0 U, odds rb p = Yb p := fun p hp => odds_curveOfOdds hOD hp
  have hsv : sellQuantile rb v = 1 / (1 + Yb v) := hOD.sellQuantile_curve ⟨hv0, hvU⟩
  refine ⟨hr', hc', hr0', ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_,
    fun x hx => hOD.curve_le_mul hx⟩
  · exact hYb_conv.congr fun p hp => (hodds p hp).symm
  · rw [hodds p ⟨hp.1, hp.2.trans_lt hvU⟩]; exact hYb_lin p hp
  · rw [hodds p ⟨hv0.trans hp.1, hp.2⟩]
    exact (diminish_monopoly hc0 hcd hlam hl hv0 hlin (fun p _ => hYnn p)).2 p hp.1
      (hpot p ⟨hv0.trans hp.1, hp.2⟩) (hrev p hp)
  · change (valueLaw (curveOfOdds U Yb)).real (Iio p) < 1
    rw [hOD.valueLaw_real_Iio_curve hp]
    have := hYb_nn p hp
    rw [div_lt_one (by linarith)]; linarith
  · rw [hsv]; exact hC1'
  · rw [hsv]; exact hmax'
  · rw [hsv]; exact hrv'

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
