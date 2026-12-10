/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.NextState

@[expose] public section

/-! # Buyer states with individual support tops

`BuyerState` (checked, frozen) ties every active buyer to the common cap `u`: `F < 1` on `(0, u)`
and strict revenue decrease on all of `(v, u)`, so every support top must equal `u`. A buyer
whose values stop below `u` violates it. `TopState r λ v U` keeps the buyer's own support top
`U` (`r x ≤ U x`), drops `F < 1`, and asks strict decrease only at prices that still sell.

Under the alternative share rule (`multiBuyer_selection`), a positive share supplies what the
inner pass needs on `(0, ū)`:

* `top_ge_of_share`: a positive share forces `ū ≤ U` (the selected cap lies below the buyer's own
  support top);
* `sell_pos_of_share`, `hF_of_share`, `hrev_of_share`: `Pr[value ≥ p] > 0`, `F < 1` on `(0, ū)`
  and strict decrease on `(v, ū)`.

Preservation, with proper tops: a zero-share buyer keeps its curve with top `min U ū`
(`topState_zero_share`); an interior positive share (`v < ū`) gives top `ū`
(`topState_interior`); the equality endpoint `v = ū` with `∆ < Ψ(v)` gives top `v`
(`topState_top`); `∆ = Ψ(v)` retires the buyer (`innerCurveEq_retired`).
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

variable {r : ℝ → ℝ}

/-- Per-buyer invariant with individual support top `U`: `r` is concave and continuous on `[0,
1]` with `r(0) = 0`, `1 < v ≤ U`, `lam > 0`, `odds r p = p / lam` on `(0, v]`, `p / (1 + odds r
p) < v / (1 + v / lam)` for `p ∈ (v, U)` whenever `0 < sellQuantile r p`, `r (sellQuantile r v)`
maximizes `r` on `[0, 1]`, `1 ≤ rightSlope r w` for `w ∈ (0, sellQuantile r v)`, and `r x ≤ U *
x` for `x ∈ [0, 1]`. -/
structure TopState (r : ℝ → ℝ) (lam v U : ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 1) r
  cont : ContinuousOn r (Icc 0 1)
  zero : r 0 = 0
  one_lt : 1 < v
  le_top : v ≤ U
  lam_pos : 0 < lam
  lin : ∀ p ∈ Ioc 0 v, odds r p = p / lam
  rev_sells : ∀ p ∈ Ioo v U, 0 < sellQuantile r p →
    p / (1 + odds r p) < v / (1 + v / lam)
  max : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v)
  c1 : ∀ w ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r w
  cap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ U * x

/-- Every common-cap state `BuyerState r lam v u` yields `TopState r lam v u`. -/
theorem BuyerState.toTopState {lam v u : ℝ} (h : BuyerState r lam v u) : TopState r lam v u :=
  ⟨h.concave, h.cont, h.zero, h.one_lt, h.le_cap, h.lam_pos, h.lin, fun p hp _ => h.rev p hp,
    h.max, h.c1, h.cap⟩

/-- Every top-atom buyer state satisfies `0 < sellQuantile r v`. -/
theorem TopState.sell_pos {lam v U : ℝ} (h : TopState r lam v U) : 0 < sellQuantile r v :=
  sellQuantile_pos_of_odds h.concave h.cont h.zero.ge (by linarith [h.one_lt]) h.lam_pos
    (h.lin v ⟨by linarith [h.one_lt], le_rfl⟩)

/-- Every top-atom buyer state satisfies `sellQuantile r v < 1`. -/
theorem TopState.sell_lt_one {lam v U : ℝ} (h : TopState r lam v U) : sellQuantile r v < 1 :=
  sellQuantile_lt_one_of_odds h.concave h.cont h.zero.ge (by linarith [h.one_lt]) h.lam_pos
    (h.lin v ⟨by linarith [h.one_lt], le_rfl⟩)

/-- Given `TopState r lam v U`, `0 < d`, and `d ≤ buyerPotC r v q` for all `q < ub`, we have `ub
≤ U`. -/
theorem top_ge_of_share {lam v U ub d : ℝ} (h : TopState r lam v U) (hd : 0 < d)
    (hsel : ∀ q, q < ub → d ≤ buyerPotC r v q) : ub ≤ U := by
  by_contra hlt
  push Not at hlt
  have hq : U < (U + ub) / 2 := by linarith
  have h1 := hsel ((U + ub) / 2) (by linarith)
  rw [buyerPotC, max_eq_left (by linarith [h.le_top]),
    buyerPot_eq_zero h.concave h.cont h.zero.ge h.cap hq] at h1
  linarith

/-- Given `TopState r lam v U`, `0 < d`, and `d ≤ buyerPotC r v q` for all `q < ub`, every `p ∈
(0, ub)` satisfies `0 < sellQuantile r p`. -/
theorem sell_pos_of_share {lam v U ub d : ℝ} (h : TopState r lam v U) (hd : 0 < d)
    (hsel : ∀ q, q < ub → d ≤ buyerPotC r v q) : ∀ p ∈ Ioo 0 ub, 0 < sellQuantile r p := by
  intro p hp
  rcases le_or_gt p v with hpv | hpv
  · exact h.sell_pos.trans_le (sellQuantile_antitone h.zero.ge hpv)
  · by_contra hs
    have hs0 : sellQuantile r p = 0 :=
      le_antisymm (not_lt.1 hs) (sellQuantile_mem h.cont h.zero.ge p).1.1
    have h1 := hsel p hp.2
    rw [buyerPotC, max_eq_left hpv.le, buyerPot, hs0, sub_zero, pricingPotential_const_one] at h1
    linarith

/-- For `TopState r lam v U`, `0 < d` and `d ≤ buyerPotC r v q` for all `q < ub`, `(valueLaw
r).real (Iio p) < 1` for every `p ∈ (0, ub)`. -/
theorem hF_of_share {lam v U ub d : ℝ} (h : TopState r lam v U) (hd : 0 < d)
    (hsel : ∀ q, q < ub → d ≤ buyerPotC r v q) :
    ∀ p ∈ Ioo 0 ub, (valueLaw r).real (Iio p) < 1 := fun p hp => by
  rw [valueLaw_real_Iio h.concave h.cont h.zero.ge]
  linarith [sell_pos_of_share h hd hsel p hp]

/-- For `TopState r lam v U`, `0 < d` and `d ≤ buyerPotC r v q` for all `q < ub`, `p / (1 + odds
r p) < v / (1 + v / lam)` for every `p ∈ (v, ub)`. -/
theorem hrev_of_share {lam v U ub d : ℝ} (h : TopState r lam v U) (hd : 0 < d)
    (hsel : ∀ q, q < ub → d ≤ buyerPotC r v q) :
    ∀ p ∈ Ioo v ub, p / (1 + odds r p) < v / (1 + v / lam) := fun p hp =>
  h.rev_sells p ⟨hp.1, hp.2.trans_le (top_ge_of_share h hd hsel)⟩
    (sell_pos_of_share h hd hsel p ⟨by linarith [hp.1, h.one_lt], hp.2⟩)

/-! ### Preservation with proper tops -/

/-- Given `TopState r lam v U`, `v ≤ ub`, and `Function.rightLim (buyerPotC r v) ub ≤ 0`, the
unchanged curve `r` satisfies `TopState r lam v (min U ub)`. -/
theorem topState_zero_share {lam v U ub : ℝ} (h : TopState r lam v U) (hvub : v ≤ ub)
    (hlow : Function.rightLim (buyerPotC r v) ub ≤ 0) : TopState r lam v (min U ub) := by
  have hcap2 := cap_of_zero_share h.concave h.cont h.zero (by linarith [h.one_lt]) hvub
    h.sell_lt_one h.max hlow
  refine ⟨h.concave, h.cont, h.zero, h.one_lt, le_min h.le_top hvub, h.lam_pos, h.lin,
    fun p hp hs => h.rev_sells p ⟨hp.1, hp.2.trans_le (min_le_left _ _)⟩ hs, h.max, h.c1,
    fun x hx => ?_⟩
  rw [min_mul_of_nonneg _ _ hx.1]
  exact le_min (h.cap x hx) (hcap2 x hx)

/-- Given `TopState r lam v U`, `v < ub`, `0 < D`, and `D ≤ buyerPotC r v q` for all `q < ub`,
`diminishCurve r D ub` satisfies `TopState (diminishCurve r D ub) (Real.exp (-D) * lam - (1 -
Real.exp (-D))) v ub`. -/
theorem topState_interior {lam v U ub D : ℝ} (h : TopState r lam v U) (hvub : v < ub)
    (hDpos : 0 < D) (hsel : ∀ q, q < ub → D ≤ buyerPotC r v q) :
    TopState (diminishCurve r D ub) (Real.exp (-D) * lam - (1 - Real.exp (-D))) v ub := by
  have hF := hF_of_share h hDpos hsel
  have hrev := hrev_of_share h hDpos hsel
  obtain ⟨-, hl, hpot, -⟩ := share_consequences h.concave h.cont h.zero h.one_lt hvub h.lam_pos
    hF h.lin hrev hDpos hsel
  obtain ⟨h1, h2, h3, -, h5, h6, -, h8, h9, -, h11⟩ :=
    diminishBuyer_next h.concave h.cont h.zero h.one_lt hvub le_rfl h.lam_pos hDpos.le hl hF
      h.lin hrev hpot h.c1
  exact ⟨h1, h2, h3, h.one_lt, hvub.le, hl, h5, fun p hp _ => h6 p hp, h9, h8,
    fun x hx => (h11 x hx).trans_eq (mul_comm _ _)⟩

/-- Given `TopState r lam v U` and `0 < D < buyerPot r v`, `diminishCurve r D v` satisfies
`TopState (diminishCurve r D v) (Real.exp (-D) * lam - (1 - Real.exp (-D))) v v`. -/
theorem topState_top {lam v U D : ℝ} (h : TopState r lam v U) (hDpos : 0 < D)
    (hDlt : D < buyerPot r v) :
    TopState (diminishCurve r D v) (Real.exp (-D) * lam - (1 - Real.exp (-D))) v v := by
  have hv0 : 0 < v := by linarith [h.one_lt]
  have hpotv := buyerPot_eq_log_of_odds h.concave h.cont h.zero.ge hv0 h.lam_pos
    (h.lin v ⟨hv0, le_rfl⟩)
  have hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) :=
    hl_of_lt_log h.lam_pos (by rw [← hpotv]; exact hDlt)
  set μ := Real.exp (-D) * lam - (1 - Real.exp (-D)) with hμ
  have hcurve : diminishCurve r D v = curveOfOdds v fun x => x / μ := by
    unfold diminishCurve
    exact JQTopAtom.curveOfOdds_congr fun x hx => by
      rw [h.lin x ⟨hx.1, hx.2.le⟩]
      exact topOdds_linear hx.1 h.lam_pos hl
  have hOD := JQTopAtom.oddsData_linear hv0 hl
  obtain ⟨-, -, -, -, hmax', -, hsell, -, -, -, -, -, hC1', -⟩ :=
    JQTopAtom.diminishTop_data h.concave h.cont h.zero h.one_lt le_rfl h.lam_pos hDpos.le hl h.lin
  rw [← hsell] at hmax' hC1'
  have hcont : Continuous (fun x : ℝ => x / μ) := continuous_id.div_const μ
  refine ⟨?_, ?_, ?_, h.one_lt, le_rfl, hl, fun p hp => ?_,
    fun p hp _ => absurd hp.2 (not_lt.2 hp.1.le), fun x hx => ?_, fun w hw => ?_, fun x hx => ?_⟩
  · rw [hcurve]; exact hOD.concaveOn_curve
  · rw [hcurve]; exact hOD.continuousOn_curve
  · rw [hcurve]; exact hOD.curve_zero
  · rw [hcurve]
    rcases lt_or_eq_of_le hp.2 with hlt | heq
    · exact odds_curveOfOdds hOD ⟨hp.1, hlt⟩
    · have hs : sellQuantile (curveOfOdds v fun x => x / μ) p = 1 / (1 + p / μ) := by
        rw [heq]
        exact hOD.sellQuantile_curve_top_of_tendsto
          ((hcont.tendsto v).mono_left nhdsWithin_le_nhds)
      have hpos : (0 : ℝ) < 1 + p / μ := by linarith [div_pos hp.1 hl]
      have hs0 : 0 < sellQuantile (curveOfOdds v fun x => x / μ) p := by
        rw [hs]; exact div_pos one_pos hpos
      rw [OddsCurve.odds_eq hOD.concaveOn_curve hOD.continuousOn_curve hOD.curve_zero.ge hs0, hs,
        one_div_one_div]
      ring
  · exact hmax' x hx
  · exact hC1' w hw
  · rw [hcurve]; exact (hOD.curve_le_mul hx).trans_eq (mul_comm _ _)


end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
