/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.StepInterface

/-! # (E1) for an algorithm-selected DIMINISH step

`lemma20_E1_diminish` needs, besides the iteration data, the potential bound on `(0, ū)` and
Lemma 21's data: a support-top triple `(u', φu, Fu)` and the pointwise data below `φu`.

* `lemma21_top_data`: supplies the cap-level triple `u' = Uₒ` (a price upper bound `r(x) ≤ Uₒ x`),
  `Fu = 1`, and `φu = sup ∂₊r` (`topVirtual r`). Then `Ψ(u', Fu) = 0 ≤ ∆` (Lemma 37),
  `1 ≤ φu ≤ u'` (fact (a)), and the
  Main Lemma 4 bound `∫_{φu}^{γ} (1 - D) ≤ (u' - φu)(1 - Fu) = 0` holds because no virtual value
  exceeds `φu`.
* `lemma20_E1_step`: (E1) for the actual step `diminishCurve r ∆ ū` when `ū` and `∆` satisfy the
  algorithm's selection invariant `∆ ≤ Ψ(q)` on `[v, ū)` (`hpot_of_selection`). Remaining
  premises: the iteration data, `Uₒ ≤ γ̄` (Lemma 16.1), and Lemma 21's pointwise data `hlower`
  below `φu` (Lemma 21.2).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

/-- The top virtual value `sup_{u ∈ (0, 1)} ∂₊r(u)`. -/
noncomputable def topVirtual (r : ℝ → ℝ) : ℝ := sSup (rightSlope r '' Ioo 0 1)

/-- Above every right slope, the virtual CDF is `1`. -/
theorem virtualCDF_eq_one_of_gt {r : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) {x : ℝ}
    (hx : ∀ w ∈ Ioo (0 : ℝ) 1, rightSlope r w < x) : virtualCDF r x = 1 := by
  unfold virtualCDF
  rw [virtualLaw_real_Iio hr]
  have : virtualQuantile r x = 0 := by
    apply le_antisymm _ (virtualQuantile_nonneg x)
    refine csSup_le (insert_nonempty _ _) ?_
    rintro w (rfl | ⟨hw, hle⟩)
    · exact le_rfl
    · exact absurd hle (not_le.2 (hx w hw))
  rw [this, sub_zero]

/-- **Cap-level upper-bound triple for Lemma 21.** For `r` concave on `[0, 1]` with `r(0) ≥ 0`,
price upper bound `r(x) ≤ Uo * x` on `[0, 1]`, `q ∈ (0, 1)` with `1 ≤ rightSlope r u` on `(0,
q)`, and `D ≥ 0` (neither continuity nor `Uo > 1` is assumed): `1 ≤ topVirtual r ≤ Uo`,
`pricingPotential (fun _ => 1) Uo ≤ D`, and `∫ x in topVirtual r..γ, (1 - virtualCDF r x) ≤ (Uo
- topVirtual r) * (1 - 1)` for every `γ : ℝ`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.5 and Appendix I (Lemma 21
/ Lemma 37; this cap-level triple with `Fu = 1` and price upper bound `Uo` is derived here). -/
theorem lemma21_top_data {r : ℝ → ℝ} {Uo q D : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hr0 : 0 ≤ r 0) (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ Uo * x) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hC1 : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope r u) (hD0 : 0 ≤ D) :
    1 ≤ topVirtual r ∧ topVirtual r ≤ Uo ∧ pricingPotential (fun _ => 1) Uo ≤ D ∧
      ∀ γ : ℝ, ∫ x in topVirtual r..γ, (1 - virtualCDF r x) ≤ (Uo - topVirtual r) * (1 - 1) := by
  have hle : ∀ w ∈ Ioo (0 : ℝ) 1, rightSlope r w ≤ Uo := fun w hw =>
    rightSlope_le_of_cap hr hr0 hcap hw
  have hbdd : BddAbove (rightSlope r '' Ioo 0 1) := ⟨Uo, by rintro _ ⟨w, hw, rfl⟩; exact hle w hw⟩
  have hne : (rightSlope r '' Ioo 0 1).Nonempty := ⟨_, ⟨q / 2, ⟨by linarith [hq.1], by
    linarith [hq.2]⟩, rfl⟩⟩
  have hw0 : q / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  refine ⟨(hC1 (q / 2) ⟨by linarith [hq.1], by linarith [hq.1]⟩).trans
    (le_csSup hbdd ⟨q / 2, hw0, rfl⟩), csSup_le hne (by rintro _ ⟨w, hw, rfl⟩; exact hle w hw),
    by simp [pricingPotential, hD0], fun γ => ?_⟩
  rw [sub_self, mul_zero]
  have hzero : ∀ x, topVirtual r < x → 1 - virtualCDF r x = 0 := fun x hx => by
    rw [virtualCDF_eq_one_of_gt hr fun w hw =>
      lt_of_le_of_lt (le_csSup hbdd ⟨w, hw, rfl⟩) hx, sub_self]
  rcases le_total (topVirtual r) γ with hγ | hγ
  · rw [intervalIntegral.integral_of_le hγ]
    apply le_of_eq
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hzero x hx.1
  · rw [intervalIntegral.integral_of_ge hγ, neg_nonpos]
    refine setIntegral_nonneg measurableSet_Ioc fun x _ => ?_
    have : virtualCDF r x ≤ 1 := measureReal_le_one
    linarith

/-- **(E1) for an algorithm-selected DIMINISH step.** Given old buyer `r` (concave and
continuous on `[0, 1]`, `r(0) = 0`, price upper bound `r(x) ≤ Uo * x`, maximizer at
`sellQuantile r v`, (C1), `rightSlope r ≤ γ`, left CDF `< 1` on `(0, Uo)`, linear odds `p / lam`
on `(0, v]`, strict monopoly on `(v, Uo)`), step `D ≥ 0` and new cutoff `ub ∈ (v, Uo]` with `ub
≤ γ`, `Uo ≤ γ'`, selection invariant `1 ≤ exp (-D) * (1 + q / odds r q)` on `[v, ub)`, the
iteration data, and the pointwise/integral lower comparison input `hlower` on `[1, topVirtual
r)`. Assume `1 < v`, `lam > 0` and the other-buyer conditions `hρ1` through `hκ`. Put `rb =
diminishCurve r D ub`. With `W(x) = ∏ i ∈ s, virtualCDF (ρ i) x`, the conclusion is `∫ x in
γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ, W(x) * (virtualCDF r x * exp (-Q γ) -
virtualCDF rb x * exp (-Q γ'))`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.3 (Algorithm 2 SUBROUTINE)
and §5.5 (Lemma 20, inequality (E1)); this conditional step wrapper is derived here. -/
theorem lemma20_E1_step {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {r : ℝ → ℝ} {κ γs Ds δs vs γ γ' D v lam Uo ub : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hslack : R γ + Real.log (1 + v * sellQuantile r v / (1 - sellQuantile r v)) ≤ R v - δs)
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ Uo * x)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hv1 : 1 < v) (hvub : v < ub) (hubUo : ub ≤ Uo) (hubγ : ub ≤ γ) (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 Uo, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v Uo, p / (1 + odds r p) < v / (1 + v / lam))
    (hsel : ∀ q ∈ Ico v ub, 1 ≤ Real.exp (-D) * (1 + q / odds r q))
    (hUoγ' : Uo ≤ γ')
    (hlower : ∀ y ∈ Ico 1 (topVirtual r),
      ∃ (p φ' Fp Fp' : ℝ),
        vs ≤ p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧ 0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x ∧
        (∀ x ∈ Ioo y φ', virtualCDF (diminishCurve r D ub) x ≤ Fp') ∧
        ∫ x in φ'..γ, virtualCDF (diminishCurve r D ub) x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        R γ + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - δs) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) -
          virtualCDF (diminishCurve r D ub) x * Real.exp (-Q γ')) := by
  have hv0 : 0 < v := by linarith
  have hvUo : v < Uo := hvub.trans_le hubUo
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hd0 : 0 < Real.exp (-D) := Real.exp_pos _
  obtain ⟨hYconv, -, -⟩ := OddsCurve.odds_convexOn_Ioo hr hc hr0le hF
  have hYnn : ∀ p, 0 ≤ odds r p := OddsCurve.odds_nonneg hr hc hr0le
  have hgt : ∀ p ∈ Ioo v Uo, p / lam < odds r p := fun p hp =>
    lt_odds_of_rev hlam hv0 hp.1 (hYnn p) (hrev p hp)
  have hpot := hpot_of_selection hlam hv0 hvUo hYconv hlin hgt hvub hubUo hsel hd0
  -- `e^{-∆} λ - (1 - e^{-∆}) > 0` from the bound at `p = v`
  have hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) := by
    have := hpot v ⟨hv0, hvub⟩
    rw [hlin v ⟨hv0, le_rfl⟩] at this
    have e : Real.exp (-D) * v - (1 - Real.exp (-D)) * (v / lam) =
        v / lam * (Real.exp (-D) * lam - (1 - Real.exp (-D))) := by field_simp
    rw [e] at this
    exact pos_of_mul_pos_right this (div_pos hv0 hlam).le
  -- the old monopoly quantile is in `(0, 1)`
  have hsv1 : sellQuantile r v < 1 := by
    have h := hF v ⟨hv0, hvUo⟩
    rw [valueLaw_real_Iio hr hc hr0le] at h
    have hY := (OddsCurve.odds_convexOn_Ioo hr hc hr0le hF).2.2 v ⟨hv0, hvUo⟩
    rw [hlin v ⟨hv0, le_rfl⟩, valueLaw_real_Iio hr hc hr0le] at hY
    by_contra hge
    push Not at hge
    have h1 : sellQuantile r v = 1 := le_antisymm (sellQuantile_mem hc hr0le v).1.2 hge
    rw [h1, sub_self, zero_div] at hY
    have : 0 < v / lam := div_pos hv0 hlam
    linarith
  have hsv0 : 0 < sellQuantile r v := by
    have h := hF v ⟨hv0, hvUo⟩
    rw [valueLaw_real_Iio hr hc hr0le] at h
    linarith
  obtain ⟨hφ1, hφU, hpot_u, hML4⟩ :=
    lemma21_top_data (D := D) hr hr0le hcap ⟨hsv0, hsv1⟩ hC1 hD0
  exact lemma20_E1_diminish s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hD0 hDs hδ0 hδ1 hκ0 hκ1 hDs_def
    hslack hρ1 hqos hqs1 hκ hr hc hr0 hmax hC1 htop hv1 hvub hubγ hlam hl
    (fun p hp => hF p ⟨hp.1, hp.2.trans_le hubUo⟩) hlin
    (fun p hp => hrev p ⟨hp.1, hp.2.trans_le hubUo⟩) hpot
    (by linarith) hUoγ' hφ1 hφU one_pos le_rfl hpot_u (hML4 γ) hlower

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
