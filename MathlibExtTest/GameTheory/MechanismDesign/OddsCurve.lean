/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.OddsCurve.Monopoly
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw

/-! # Odds and revenue curves: client checks

* The convex odds `p/θ.r` (scale parameter `θ.r > 0`) on `(0, θ.v)` rebuild exactly the triangular
  law `triLaw θ` of `TriangularValueLaw`, with top-atom mass `θ.r / (θ.v + θ.r)` (not `θ.r`), and
  its monopoly quantile is `θ.r / (θ.v + θ.r)`.
* Negative control: odds `≡ 1` (convex, but not tending to `0` at `0`) are not the odds of any
  continuous concave revenue curve with `r(0) ≥ 0, r(1) ≥ 0`.
* Strict inequality in `le_revenue`: for the point mass at `1`, `q = 1/2` posts `1` and earns
  `1 > 1/2`.
* Interior vs. assigned top (`u = 2`, `Y(p) = p` on `(0, 2)`, `Y(2) = 0`): `OddsData 2 Y` holds,
  the left limit at `2` fails, selling probability at `2` is `1/3` (not `1 = 1/(1 + Y(2))`), and
  receipt at `2` is `2/3`; above `2` (at `p = 3`), survival is `0` and `odds` evaluates to `0` by
  total division by zero.
* Both clauses of `isMonopoly_iff`: at `v = 1/2` for the point mass at `1`, clause 1 holds without
  clause 2; at `v = 3/4` for `r(q) = q(1 - q)`, clause 2 holds without clause 1; on `min(2q, 1)`
  every price in `[1, 2]` is a monopoly price.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.OddsCurve

namespace MathlibExtTest.OddsCurve

variable (θ : SingleItemPricing.TriParam)

/-- The linear odds `p/θ.r` of a triangular law. -/
lemma triOdds : OddsData θ.v (fun p => p / θ.r) where
  pos := θ.v_pos
  nonneg := fun p hp => div_nonneg hp.1.le θ.r_pos.le
  mono := fun x _ y _ hxy => div_le_div_of_nonneg_right hxy θ.r_pos.le
  convex := (convexOn_id (convex_Ioo 0 θ.v)).smul (inv_nonneg.2 θ.r_pos.le) |>.congr
    (fun x _ => by simp [div_eq_inv_mul])
  lim_zero := by
    have : Tendsto (fun p : ℝ => p / θ.r) (𝓝 0) (𝓝 (0 / θ.r)) := tendsto_id.div_const _
    rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds

/-- **Actual-law client.** The law built from the odds `p/c` is the triangular law. -/
example : valueLaw (curveOfOdds θ.v (fun p => p / θ.r)) = SingleItemPricing.triLaw θ := by
  have h := triOdds θ
  have hc := h.continuousOn_curve
  have hr := h.concaveOn_curve
  have h0 : 0 ≤ curveOfOdds θ.v (fun p => p / θ.r) 0 := h.curve_zero.ge
  refine Measure.ext_of_Ici _ _ fun p => ?_
  have e1 := valueLaw_real_Ici hr hc h0 p
  have e2 := SingleItemPricing.acceptProb_triLaw θ p
  rw [SingleItemPricing.acceptProb] at e2
  rw [measureReal_def] at e1 e2
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), e1, e2]
  have hr0 := θ.r_pos
  rcases le_or_gt p 0 with hp | hp
  · rw [h.sellQuantile_curve_of_nonpos hp, ite_eq_right (by linarith [θ.v_pos]),
      max_eq_right hp, zero_add, div_self hr0.ne']
  rcases lt_trichotomy p θ.v with hpv | hpv | hpv
  · rw [h.sellQuantile_curve ⟨hp, hpv⟩, ite_eq_right (by linarith), max_eq_left hp.le]
    field_simp; ring
  · subst hpv
    have hlim : Tendsto (fun p => p / θ.r) (𝓝[<] θ.v) (𝓝 (θ.v / θ.r)) :=
      ((tendsto_id.div_const _)).mono_left nhdsWithin_le_nhds
    rw [h.sellQuantile_curve_top_of_tendsto hlim, ite_eq_right (lt_irrefl _),
      max_eq_left θ.v_pos.le]
    field_simp; ring
  · rw [h.sellQuantile_curve_of_lt hpv, ite_eq_left hpv]

/-- Its monopoly quantile `θ.r / (θ.v + θ.r) = 1 / (1 + θ.v / θ.r)` maximizes the curve on
`[0, 1]` and satisfies `r(q̄) = θ.v * q̄`. -/
example :
    (∀ x ∈ Icc (0 : ℝ) 1,
      curveOfOdds θ.v (fun p => p / θ.r) x ≤
        curveOfOdds θ.v (fun p => p / θ.r) (1 / (1 + θ.v / θ.r))) ∧
    curveOfOdds θ.v (fun p => p / θ.r) (1 / (1 + θ.v / θ.r)) =
      θ.v * (1 / (1 + θ.v / θ.r)) := by
  have h := triOdds θ
  exact (h.curve_max_of_odds ⟨θ.v_pos, le_rfl⟩ (fun p hp => by
    have hr0 := θ.r_pos
    rw [div_le_div_iff₀ (by have := hp.1; positivity) (by have := θ.v_pos; positivity)]
    have := hp.2.le
    field_simp
    nlinarith [hp.1]) (fun _ =>
    (tendsto_id.div_const _).mono_left nhdsWithin_le_nhds)).2

/-- Forward direction on the triangular curve `min (v q) (c (1 - q))`. -/
example : ConvexOn ℝ (positiveDomain (fun q => min (θ.v * q) (θ.r * (1 - q))))
    (odds (fun q => min (θ.v * q) (θ.r * (1 - q)))) := by
  refine odds_convexOn ?_ (by fun_prop) (by simp [θ.r_pos.le])
  refine ConcaveOn.inf ?_ ?_
  · exact (concaveOn_id (convex_Icc 0 1)).smul θ.v_pos.le |>.congr (fun x _ => by simp)
  · refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; nlinarith

/-- **Negative control.** Odds identically `1` near `0` (convex, but not tending to `0`) are not
the odds of any continuous concave curve with `r(0) ≥ 0` and `r(1) ≥ 0`: the left CDF `1/2`
near `0` would need an atom at `0`. -/
theorem no_curve_of_half_atom_at_zero : ¬ ∃ r : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) r ∧
    ContinuousOn r (Icc 0 1) ∧ 0 ≤ r 0 ∧ 0 ≤ r 1 ∧
    ∀ p ∈ Ioo (0 : ℝ) 1, (valueLaw r).real (Iio p) = 1 / 2 := by
  rintro ⟨r, hr, hc, h0, h1, hF⟩
  have hS : ∀ p ∈ Ioo (0 : ℝ) 1, sellQuantile r p = 1 / 2 := fun p hp => by
    have := hF p hp; rw [valueLaw_real_Iio hr hc h0] at this; linarith
  -- `r(1/2) ≥ p/2` for all `p < 1`, so `r(1/2) ≥ 1/2`
  have hhalf : 1 / 2 ≤ r (1 / 2) := by
    have hle : ∀ p ∈ Ioo (0 : ℝ) 1, p * (1 / 2) ≤ r (1 / 2) := fun p hp => by
      have := (sellQuantile_mem hc h0 p).2; rwa [hS p hp] at this
    have ht : Tendsto (fun p : ℝ => p * (1 / 2)) (𝓝[<] 1) (𝓝 (1 * (1 / 2))) :=
      ((tendsto_id.mul_const _)).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto ht (by
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with p hp
      exact hle p ⟨by linarith [hp.1], hp.2⟩)
    linarith
  -- `r(3/4) ≤ p · 3/4` for all small `p > 0`, so `r(3/4) ≤ 0`
  have hthree : r (3 / 4) ≤ 0 := by
    have hlt : ∀ p ∈ Ioo (0 : ℝ) 1, r (3 / 4) < p * (3 / 4) := fun p hp => by
      by_contra hge; push Not at hge
      have : (3 / 4 : ℝ) ≤ sellQuantile r p :=
        le_csSup (bddAbove_sellSet p) ⟨⟨by norm_num, by norm_num⟩, hge⟩
      rw [hS p hp] at this; norm_num at this
    have ht : Tendsto (fun p : ℝ => p * (3 / 4)) (𝓝[>] 0) (𝓝 (0 * (3 / 4))) :=
      ((tendsto_id.mul_const _)).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto ht (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      exact (hlt p hp).le)
    linarith
  have hc' := hr.2 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc'
  norm_num at hc'
  linarith

/-- The odds `≡ 1` themselves are convex, monotone and nonnegative on `(0, 1)`: only the
endpoint condition fails. -/
example : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun _ => (1 : ℝ)) ∧ ¬ Tendsto (fun _ : ℝ => (1 : ℝ))
    (𝓝[>] 0) (𝓝 0) := by
  refine ⟨convexOn_const 1 (convex_Ioo 0 1), fun ht => ?_⟩
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this

/-- **Lower-endpoint boundary.** Point mass at `1` (`r(q) = q`): the quantile `1` maximizes `r`
and `1/2` sells surely, but `1/2` is not a monopoly price. -/
example : (∀ x ∈ Icc (0 : ℝ) 1, x ≤ sellQuantile id (1 / 2)) ∧
    ¬ ∀ p, revenue id p ≤ revenue id (1 / 2) := by
  have hc : ContinuousOn (id : ℝ → ℝ) (Icc 0 1) := continuous_id.continuousOn
  have hS : sellQuantile id (1 / 2) = 1 :=
    le_antisymm (sellQuantile_mem hc le_rfl _).1.2
      (le_csSup (bddAbove_sellSet _) ⟨⟨zero_le_one, le_rfl⟩, by norm_num⟩)
  have hS1 : sellQuantile id 1 = 1 :=
    le_antisymm (sellQuantile_mem hc le_rfl _).1.2
      (le_csSup (bddAbove_sellSet _) ⟨⟨zero_le_one, le_rfl⟩, by norm_num⟩)
  refine ⟨fun x hx => by rw [hS]; exact hx.2, fun h => ?_⟩
  have := h 1
  rw [revenue, revenue, hS, hS1] at this
  norm_num at this

/-- The selling quantile of the flat-top curve `min(2q, 1)` at a price `v ∈ [1, 2]` is `1/v`. -/
lemma sellQuantile_flat {v : ℝ} (hv1 : 1 ≤ v) (hv2 : v ≤ 2) :
    sellQuantile (fun q : ℝ => min (2 * q) 1) v = 1 / v := by
  have hv0 : 0 < v := by linarith
  have hmem : 1 / v ∈ sellSet (fun q : ℝ => min (2 * q) 1) v := by
    refine ⟨⟨by positivity, by rw [div_le_one hv0]; exact hv1⟩, ?_⟩
    rw [mul_one_div_cancel hv0.ne']
    refine le_min ?_ le_rfl
    rw [mul_one_div, le_div_iff₀ hv0]; linarith
  refine le_antisymm (csSup_le ⟨_, hmem⟩ fun q hq => ?_) (le_csSup (bddAbove_sellSet _) hmem)
  rw [le_div_iff₀ hv0]
  have := hq.2
  have := min_le_right (2 * q) 1
  linarith [mul_comm v q]

/-- **Flat top.** For `r(q) = min(2q, 1)`, every price in `[1, 2]` is a monopoly price: the
maximal piece of `r` makes monopoly prices non-unique. -/
example : ∀ v ∈ Icc (1 : ℝ) 2,
    ∀ p, revenue (fun q : ℝ => min (2 * q) 1) p ≤ revenue (fun q : ℝ => min (2 * q) 1) v := by
  have hr : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => min (2 * q) 1) :=
    ((concaveOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 2)).inf
      (concaveOn_const 1 (convex_Icc 0 1)) |>.congr (fun x _ => by simp)
  have hc : ContinuousOn (fun q : ℝ => min (2 * q) 1) (Icc 0 1) := by fun_prop
  have key : ∀ v : ℝ, 1 ≤ v → v ≤ 2 →
      ∀ p, revenue (fun q : ℝ => min (2 * q) 1) p ≤ revenue (fun q : ℝ => min (2 * q) 1) v := by
    intro v hv1 hv2
    refine (isMonopoly_iff hr hc (by norm_num) (by norm_num) v).2 ⟨fun x _ => ?_, ?_⟩
    · rw [sellQuantile_flat hv1 hv2]
      have : (1 : ℝ) ≤ 2 * (1 / v) := by rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
      simp only [min_eq_right this]
      exact min_le_right _ _
    · rw [sellQuantile_flat hv1 hv2]
      have : (1 : ℝ) ≤ 2 * (1 / v) := by rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
      simp only [min_eq_right this]
      field_simp
  exact fun v hv => key v hv.1 hv.2

/-- **Strict inequality in `le_revenue`.** For the point mass at `1` (`r = id`), `q = 1/2` posts
price `r(1/2)/(1/2) = 1` and earns `1 > 1/2 = r(1/2)`. -/
example : (id : ℝ → ℝ) (1 / 2) < revenue id ((id : ℝ → ℝ) (1 / 2) / (1 / 2)) := by
  have hc : ContinuousOn (id : ℝ → ℝ) (Icc 0 1) := continuous_id.continuousOn
  have hS1 : sellQuantile id 1 = 1 :=
    le_antisymm (sellQuantile_mem hc le_rfl _).1.2
      (le_csSup (bddAbove_sellSet _) ⟨⟨zero_le_one, le_rfl⟩, by norm_num⟩)
  simp only [id, revenue, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), hS1]
  norm_num

/-- **Interior vs. assigned top (`u = 2`, `Y(p) = p` on `(0, 2)`, `Y(2) = 0`).**
`OddsData 2 Y` depends only on the interior `(0, 2)`: assigning `Y(2) = 0` violates the left-limit
hypothesis, so the actual selling probability at `2` is `1/3` (not `1 = 1/(1 + Y(2))`), the
receipt at `2` is `2/3` (not `2`), and above the top at `p = 3` survival is `0` while Lean's total
division by zero evaluates `odds` to `0`. -/
example :
    let Y : ℝ → ℝ := fun p => if p < 2 then p else 0
    OddsData 2 Y ∧
    ¬ Tendsto Y (𝓝[<] 2) (𝓝 (Y 2)) ∧
    sellQuantile (curveOfOdds 2 Y) 2 = 1 / 3 ∧
    (valueLaw (curveOfOdds 2 Y)).real (Ici 2) = 1 / 3 ∧
    revenue (curveOfOdds 2 Y) 2 = 2 / 3 ∧
    (valueLaw (curveOfOdds 2 Y)).real (Ici 3) = 0 ∧
    odds (curveOfOdds 2 Y) 3 = 0 := by
  intro Y
  have hY_int : ∀ p ∈ Ioo (0 : ℝ) 2, Y p = p := fun p hp => ite_eq_left hp.2
  have hY2 : Y 2 = 0 := ite_eq_right (lt_irrefl _)
  have hdata : OddsData 2 Y :=
    { pos := by norm_num
      nonneg := fun p hp => by rw [hY_int p hp]; exact hp.1.le
      mono := fun x hx y hy hxy => by rw [hY_int x hx, hY_int y hy]; exact hxy
      convex := (convexOn_id (convex_Ioo (0 : ℝ) 2)).congr fun p hp => (hY_int p hp).symm
      lim_zero := by
        refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with p hp
        exact (hY_int p hp).symm }
  have hlim2 : Tendsto Y (𝓝[<] 2) (𝓝 2) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 2)] with p hp
    exact (hY_int p hp).symm
  have hnotlim : ¬ Tendsto Y (𝓝[<] 2) (𝓝 (Y 2)) := by
    intro h
    have heq := tendsto_nhds_unique hlim2 h
    rw [hY2] at heq
    norm_num at heq
  have hS2 : sellQuantile (curveOfOdds 2 Y) 2 = 1 / 3 := by
    rw [hdata.sellQuantile_curve_top]
    have hne : ((fun p => 1 / (1 + Y p)) '' Ioo (0 : ℝ) 2).Nonempty :=
      ⟨_, ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    have hbdd : BddBelow ((fun p => 1 / (1 + Y p)) '' Ioo (0 : ℝ) 2) := ⟨0, by
      rintro _ ⟨p, hp, rfl⟩; dsimp only; rw [hY_int p hp]; have := hp.1; positivity⟩
    apply le_antisymm
    · have ht : Tendsto (fun p => 1 / (1 + Y p)) (𝓝[<] 2) (𝓝 (1 / (1 + 2))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hlim2) (by norm_num)
      have hge := ge_of_tendsto ht (by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 2)] with p hp
        exact csInf_le hbdd ⟨p, hp, rfl⟩)
      have h13 : (1 : ℝ) / (1 + 2) = 1 / 3 := by norm_num
      rwa [h13] at hge
    · refine le_csInf hne ?_
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [hY_int p hp]
      have : (1 : ℝ) + p ≤ 3 := by linarith [hp.2]
      exact one_div_le_one_div_of_le (by linarith [hp.1]) this
  have hIci2 : (valueLaw (curveOfOdds 2 Y)).real (Ici 2) = 1 / 3 := by
    rw [valueLaw_real_Ici hdata.concaveOn_curve hdata.continuousOn_curve hdata.curve_zero.ge, hS2]
  have hrev2 : revenue (curveOfOdds 2 Y) 2 = 2 / 3 := by
    rw [revenue, hS2]; norm_num
  have hIci3 : (valueLaw (curveOfOdds 2 Y)).real (Ici 3) = 0 := by
    rw [valueLaw_real_Ici hdata.concaveOn_curve hdata.continuousOn_curve hdata.curve_zero.ge,
      hdata.sellQuantile_curve_of_lt (by norm_num : (2 : ℝ) < 3)]
  have hodds3 : odds (curveOfOdds 2 Y) 3 = 0 := by
    rw [odds, hIci3, div_zero]
  exact ⟨hdata, hnotlim, hS2, hIci2, hrev2, hIci3, hodds3⟩

/-- **Clause 2 without Clause 1 in `isMonopoly_iff`.** For `r(q) = q(1 - q)` (uniform `[0, 1]`),
at `v = 3/4` we have `S(3/4) = 1/4` and `r(S(3/4)) = (3/4) S(3/4)`, yet `3/4` is not a monopoly
price because `v = 1/2` earns `1/4 > 3/16`. -/
example :
    let r : ℝ → ℝ := fun q => q * (1 - q)
    r (sellQuantile r (3 / 4)) = (3 / 4) * sellQuantile r (3 / 4) ∧
    ¬ ∀ p, revenue r p ≤ revenue r (3 / 4) := by
  intro r
  have hS34 : sellQuantile r (3 / 4) = 1 / 4 := by
    have hmem : (1 / 4 : ℝ) ∈ sellSet r (3 / 4) := ⟨⟨by norm_num, by norm_num⟩, by norm_num [r]⟩
    refine le_antisymm (csSup_le ⟨_, hmem⟩ fun q hq => ?_) (le_csSup (bddAbove_sellSet _) hmem)
    have h1 := hq.2
    simp only [r] at h1
    rcases eq_or_lt_of_le hq.1.1 with h0 | h0
    · linarith
    · nlinarith
  have hS12 : sellQuantile r (1 / 2) = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈ sellSet r (1 / 2) := ⟨⟨by norm_num, by norm_num⟩, by norm_num [r]⟩
    refine le_antisymm (csSup_le ⟨_, hmem⟩ fun q hq => ?_) (le_csSup (bddAbove_sellSet _) hmem)
    have h1 := hq.2
    simp only [r] at h1
    rcases eq_or_lt_of_le hq.1.1 with h0 | h0
    · linarith
    · nlinarith
  refine ⟨by rw [hS34]; norm_num [r], fun h => ?_⟩
  have h12 := h (1 / 2)
  rw [revenue, revenue, hS12, hS34] at h12
  norm_num at h12

/-- **Formula `revenue r p` vs. actual posted-price expected revenue without concavity.**
For `r(q) = q * |2q - 1|` (continuous on `[0, 1]` with `r(0) = 0` and `r(1) = 1`, not concave),
at `p = 1/2` we have `sellQuantile r (1/2) = 1` so `revenue r (1/2) = 1/2`, whereas the actual
selling probability under `valueLaw r` is `(valueLaw r).real (Ici (1/2)) = 1/2`, giving actual
expected revenue `(1/2) * (1/2) = 1/4 ≠ 1/2`. At `q = 3/4` the price `r(q)/q` is `1/2`,
but the actual receipt `1/4` is strictly less than `r(q) = 3/8`. -/
example :
    let r : ℝ → ℝ := fun q => q * |2 * q - 1|
    ContinuousOn r (Icc 0 1) ∧ r 0 = 0 ∧
    revenue r (1 / 2) = 1 / 2 ∧
    (valueLaw r).real (Ici (1 / 2)) = 1 / 2 ∧
    revenue r (1 / 2) ≠ (1 / 2) * (valueLaw r).real (Ici (1 / 2)) ∧
    r (3 / 4) / (3 / 4) = 1 / 2 ∧
    (1 / 2) * (valueLaw r).real (Ici (1 / 2)) < r (3 / 4) := by
  intro r
  have hc : ContinuousOn r (Icc 0 1) := by fun_prop
  have hr0 : r 0 = 0 := by simp [r]
  have hS : sellQuantile r (1 / 2) = 1 :=
    le_antisymm (sellQuantile_mem hc hr0.ge _).1.2
      (le_csSup (bddAbove_sellSet _) ⟨⟨zero_le_one, le_rfl⟩, by norm_num [r]⟩)
  have hrev : revenue r (1 / 2) = 1 / 2 := by rw [revenue, hS, mul_one]
  have hmeas : Measurable (fun q : ℝ => r q / q) := by
    refine Measurable.div ?_ measurable_id
    exact measurable_id.mul (continuous_abs.measurable.comp
      ((measurable_const.mul measurable_id).sub measurable_const))
  have hlaw : (valueLaw r).real (Ici (1 / 2)) = 1 / 2 := by
    rw [valueLaw, measureReal_def, Measure.map_apply hmeas measurableSet_Ici,
      quantileLaw, Measure.restrict_apply (hmeas measurableSet_Ici)]
    have hset : (fun q : ℝ => r q / q) ⁻¹' Ici (1 / 2) ∩ Ioc (0 : ℝ) 1 =
        Ioc (0 : ℝ) (1 / 4) ∪ Icc (3 / 4 : ℝ) 1 := by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc, mem_union, mem_Icc]
      constructor
      · rintro ⟨hq, hq0, hq1⟩
        have hdiv : r q / q = |2 * q - 1| := by simp [r, hq0.ne']
        rw [hdiv, le_abs] at hq
        rcases hq with h1 | h2
        · exact Or.inr ⟨by linarith, hq1⟩
        · exact Or.inl ⟨hq0, by linarith⟩
      · rintro (⟨hq0, hq14⟩ | ⟨hq34, hq1⟩)
        · have hdiv : r q / q = |2 * q - 1| := by simp [r, hq0.ne']
          refine ⟨?_, hq0, by linarith⟩
          rw [hdiv, le_abs]; exact Or.inr (by linarith)
        · have hq0 : 0 < q := by linarith
          have hdiv : r q / q = |2 * q - 1| := by simp [r, hq0.ne']
          refine ⟨?_, hq0, hq1⟩
          rw [hdiv, le_abs]; exact Or.inl (by linarith)
    rw [hset, measure_union (Set.disjoint_left.2 fun x hx1 hx2 => by linarith [hx1.2, hx2.1])
      measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc]
    norm_num [ENNReal.toReal_add]
  refine ⟨hc, hr0, hrev, hlaw, ?_, ?_, ?_⟩
  · rw [hrev, hlaw]
    norm_num
  · norm_num [r]
  · rw [hlaw]
    norm_num [r]

/-! ### Axioms of the headline results -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.OddsCurve.odds_convexOn' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms odds_convexOn

/--
info: 'MathlibExt.GameTheory.MechanismDesign.OddsCurve.odds_convexOn_Ioo' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms odds_convexOn_Ioo

/--
info: 'MathlibExt.GameTheory.MechanismDesign.OddsCurve.OddsData.concaveOn_curve' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OddsData.concaveOn_curve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.OddsCurve.OddsData.valueLaw_real_Iio_curve' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OddsData.valueLaw_real_Iio_curve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.OddsCurve.OddsData.sellQuantile_curve_top' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OddsData.sellQuantile_curve_top

/--
info: 'MathlibExt.GameTheory.MechanismDesign.OddsCurve.isMonopoly_iff' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMonopoly_iff

/--
info: 'MathlibExt.GameTheory.MechanismDesign.OddsCurve.OddsData.curve_max_of_odds' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OddsData.curve_max_of_odds

end MathlibExtTest.OddsCurve
