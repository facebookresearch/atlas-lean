/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.NextStateTop
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OrderedPassQuantiles
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OrderedHybridObjective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The hybrid pass with individual buyer support tops

Under the alternative selection rule, only a positive share requires selling
throughout the interval below the selected cap. A buyer with a shorter support
may have zero share. These results use the existing buyer transitions and the
actual hybrid P1 virtual integral, not mechanism-level optimal revenue.
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds)

/-- **(E1) for every process of the inner pass**, with shares that may vanish and `v_k ≤ ū`
(interior, top-atom and retirement branches). Selling and strict revenue decay below
`ub` are required only for buyers with positive share. -/
theorem innerPass_le_positive_support {n : ℕ} {rr : ℕ → ℝ → ℝ} {d vv lam qold qnew qs γ : ℕ → ℝ}
    {κ γs Ds δs vs ub : ℝ}
    (hvs : 1 < vs) (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    -- the outer data
    (hγpos : ∀ k ≤ n, 1 < γ k) (hγ0 : γ 0 ≤ γs)
    (hRstep : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd0 : ∀ k < n, 0 ≤ d k) (hdDs : ∀ k < n, d k ≤ Ds)
    (hsel : ∀ k < n, 0 < d k → ∀ q, q < ub → d k ≤ buyerPotC (rr k) (vv k) q)
    (hbey : ∀ k < n, 0 < d k → ∀ p, ub < p → buyerPotC (rr k) (vv k) p ≤ d k)
    (h33 : ∀ p ∈ Ioc 1 ub, R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs)
    -- each buyer at the start of the iteration
    (hr : ∀ k < n, ConcaveOn ℝ (Icc 0 1) (rr k)) (hc : ∀ k < n, ContinuousOn (rr k) (Icc 0 1))
    (hr0 : ∀ k < n, rr k 0 = 0)
    (hmax : ∀ k < n, ∀ x ∈ Icc (0 : ℝ) 1, rr k x ≤ rr k (sellQuantile (rr k) (vv k)))
    (hC1 : ∀ k < n, ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ k < n, ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ k)
    (hv1 : ∀ k < n, 1 < vv k) (hvvs : ∀ k < n, vs ≤ vv k) (hvγs : ∀ k < n, vv k ≤ γs)
    (hvub : ∀ k < n, vv k ≤ ub) (hlam : ∀ k < n, 0 < lam k)
    (hF : ∀ k < n, 0 < d k → ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ k < n, ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam k)
    (hrev : ∀ k < n, 0 < d k → ∀ p ∈ Ioo (vv k) ub,
      p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam k))
    -- the other buyers' quantile data, inequalities (6)–(7)
    (hold1 : ∀ i < n, virtualCDF (rr i) 1 = 1 - qold i)
    (hnew1 : ∀ i < n, virtualCDF (innerCurveEq rr vv d ub i) 1 = 1 - qnew i)
    (hqold : ∀ i < n, qold i ≤ qs i) (hqnew : ∀ i < n, qnew i ≤ qs i)
    (hqs0 : ∀ i < n, 0 ≤ qs i) (hqs1 : ∀ i < n, qs i ≤ 1)
    (hκ : κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)) :
    ∀ k < n,
      ∫ x in γ (k + 1)..γ k, (Real.exp (-Q x) - Real.exp (-Q (γ (k + 1)))) ≤
        ∫ x in (1 : ℝ)..γ k, (∏ i ∈ (Finset.range n).erase k,
            virtualCDF (hybridCurveEq rr vv d ub k i) x) *
          (virtualCDF (rr k) x * Real.exp (-Q (γ k)) -
            virtualCDF (innerCurveEq rr vv d ub k) x * Real.exp (-Q (γ (k + 1)))) := by
  intro k hk
  -- `R(γ_j) = R(γ_0) + ∑_{i<j} ∆_i` and `γ_j ≤ γ_0`
  have hRsum : ∀ j ≤ n, R (γ j) = R (γ 0) + ∑ i ∈ Finset.range j, d i := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hRstep j (by omega), ih (by omega), Finset.sum_range_succ]
      ring
  have hγle : ∀ j ≤ n, γ j ≤ γ 0 := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      exact (gamma_le (hγpos j (by omega)) (hγpos (j + 1) hj) (hRstep j (by omega))
        (hd0 j (by omega))).trans (ih (by omega))
  have hγk : γ k ≤ γs := (hγle k hk.le).trans hγ0
  have hk1 : 1 < γ k := hγpos k hk.le
  have hk1' : 1 < γ (k + 1) := hγpos (k + 1) hk
  set v := vv k with hv
  have hv0 : 0 < v := by linarith [hv1 k hk]
  have hub1 : 1 < ub := (hv1 k hk).trans_le (hvub k hk)
  -- `∆* ≤ δ*`
  have hDsδ : Ds ≤ δs := by
    have hγs1 : 1 < γs := (hv1 k hk).trans_le (hvγs k hk)
    have hvsγ : vs ≤ γs := (hvvs k hk).trans (hvγs k hk)
    have hsq : γs ≤ γs ^ 2 := by nlinarith
    have hfrac : (vs - 1) / (3 * γs ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hfrac0 : 0 ≤ (vs - 1) / (3 * γs ^ 2) := div_nonneg (by linarith) (by positivity)
    have h1 : (vs - 1) / (3 * γs ^ 2) * κ ≤ 1 :=
      (mul_le_mul hfrac hκ1 hκ0.le zero_le_one).trans (by norm_num)
    rw [hDs_def]
    exact mul_le_of_le_one_left hδ0.le h1
  -- the processed and the remaining buyers
  set A := (Finset.range n).filter (· < k) with hA
  set B := (Finset.range n).filter (fun i => ¬ i < k) with hB
  have hkB : k ∈ B := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, lt_irrefl k⟩
  have hAB : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hAr : A = Finset.range k := by
    ext i; simp only [hA, Finset.mem_filter, Finset.mem_range]; omega
  have hUr : A ∪ B = Finset.range n :=
    Finset.filter_union_filter_not_eq (fun i => i < k) (Finset.range n)
  -- the decrements of the processed buyers on `[v, ū]`
  have hdim : ∀ i ∈ A, ∀ p ∈ Icc v ub,
      buyerPot (innerCurveEq rr vv d ub i) p = buyerPot (rr i) p - d i := by
    intro i hi p hp
    have hin : i < n := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hp0 : 0 < p := hv0.trans_le hp.1
    by_cases hdi : 0 < d i
    · rcases lt_or_eq_of_le (hvub i hin) with hlt | heq
      · rw [innerCurveEq_of_lt hdi (share_lt_pot (hr i hin) (hc i hin) (hr0 i hin) (hv1 i hin)
          hlt (hlam i hin) (hF i hin hdi) (hlin i hin) (hrev i hin hdi) hdi (hsel i hin hdi))]
        exact buyerPot_share_Ioc (hr i hin) (hc i hin) (hr0 i hin) (hv1 i hin) hlt
          (hlam i hin) (hF i hin hdi) (hlin i hin) (hrev i hin hdi) hdi (hsel i hin hdi) ⟨hp0, hp.2⟩
      · have hlin' : ∀ x ∈ Ioc 0 ub, odds (rr i) x = x / lam i := by
          rw [← heq]; exact hlin i hin
        by_cases hge : buyerPot (rr i) (vv i) ≤ d i
        · rw [innerCurveEq_of_ge hdi hge]
          exact buyerPot_retire_Ioc (hr i hin) (hc i hin) (hr0 i hin) (hlam i hin) (hlin i hin)
            (le_antisymm (share_le_pot (hvub i hin) (hsel i hin hdi)) hge)
            ⟨hp0, by rw [heq]; exact hp.2⟩
        · rw [innerCurveEq_of_lt hdi (not_le.1 hge)]
          exact buyerPot_top_Ioc (hr i hin) (hc i hin) (hr0 i hin) (hp0.trans_le hp.2)
            (hlam i hin) hlin' (by rw [← heq]; exact not_le.1 hge) ⟨hp0, hp.2⟩
    · have hle : d i ≤ 0 := not_lt.1 hdi
      rw [innerCurveEq_of_nonpos hle, le_antisymm hle (hd0 i hin), sub_zero]
  -- buyer `k`'s slack on `[v, ū]`
  have hslackAll := slackAll_process (rr := rr) (rb := innerCurveEq rr vv d ub) hkB hAB hdim
    (fun i _ p hp => buyerPot_nonneg_all _ (hv0.trans_le hp.1).le)
    (fun i _ p hp => buyerPot_nonneg_all _ (hv0.trans_le hp.1).le)
    (Rγk := R (γ k)) (Rγ := R (γ 0)) (by rw [hAr]; exact hRsum k hk.le)
    (fun p hp => by
      rw [hUr]
      exact h33 p ⟨(hv1 k hk).trans_le hp.1, hp.2⟩)
  rcases eq_or_lt_of_le (hd0 k hk) with hdk | hdk
  · -- zero share
    have hγeq : γ (k + 1) = γ k :=
      gamma_eq_of_zero hk1 hk1' (by rw [hRstep k hk, ← hdk])
    have hcurve : innerCurveEq rr vv d ub k = rr k := by
      have hle : d k ≤ 0 := by rw [← hdk]
      exact innerCurveEq_of_nonpos hle
    rw [hγeq, hcurve]
    exact lemma20_E1_zero _ _ _ _
  · -- positive share
    have hγlt : γ (k + 1) < γ k := gamma_lt_of_pos hk1 hk1' (hRstep k hk) hdk
    have hubγ' : ub ≤ γ (k + 1) := by
      have hsl := hslackAll ub ⟨hvub k hk, le_rfl⟩
      rw [← buyerPot_eq'] at hsl
      exact le_gamma hub1 hk1' (hRstep k hk) hsl (buyerPot_nonneg_all _ (by linarith))
        ((hdDs k hk).trans hDsδ)
    -- the other buyers
    have hκ' : κ ≤ ∏ i ∈ (Finset.range n).erase k, (1 - qs i) := by
      have hmem : k ∈ Finset.range n := Finset.mem_range.2 hk
      rw [← Finset.mul_prod_erase (Finset.range n) (fun i => 1 - qs i) hmem] at hκ
      have hP : 0 ≤ ∏ i ∈ (Finset.range n).erase k, (1 - qs i) :=
        Finset.prod_nonneg fun i hi => by
          linarith [hqs1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))]
      have h1 : 1 - qs k ≤ 1 := by linarith [hqs0 k hk]
      have h2 := mul_le_mul_of_nonneg_right h1 hP
      rw [one_mul] at h2
      exact hκ.trans h2
    have hρ1 : ∀ i ∈ (Finset.range n).erase k, virtualCDF (hybridCurveEq rr vv d ub k i) 1 =
        1 - (if i < k then qnew i else qold i) := by
      intro i hi
      have hin := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
      unfold hybridCurveEq
      split_ifs
      · exact hnew1 i hin
      · exact hold1 i hin
    have hqos : ∀ i ∈ (Finset.range n).erase k,
        (if i < k then qnew i else qold i) ≤ qs i := by
      intro i hi
      have hin := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
      split_ifs
      · exact hqnew i hin
      · exact hqold i hin
    have hqs1' : ∀ i ∈ (Finset.range n).erase k, qs i ≤ 1 := fun i hi =>
      hqs1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))
    rcases lt_or_eq_of_le (hvub k hk) with hlt | heq
    · -- interior: `v_k < ū`
      rw [innerCurveEq_of_lt hdk (share_lt_pot (hr k hk) (hc k hk) (hr0 k hk) (hv1 k hk) hlt
        (hlam k hk) (hF k hk hdk) (hlin k hk) (hrev k hk hdk) hdk (hsel k hk hdk))]
      exact lemma20_E1_share ((Finset.range n).erase k) (hybridCurveEq rr vv d ub k)
        (qo := fun i => if i < k then qnew i else qold i) (qs := qs)
        hvs (hvvs k hk) (hvγs k hk) hk1' hγlt hγk (hRstep k hk) hdk (hdDs k hk) hδ0 hδ1 hκ0 hκ1
        hDs_def hρ1 hqos hqs1' hκ' (hr k hk) (hc k hk) (hr0 k hk) (hmax k hk) (hC1 k hk)
        (htop k hk) (hv1 k hk) hlt hubγ' (hlam k hk) (hF k hk hdk) (hlin k hk) (hrev k hk hdk)
        (hsel k hk hdk) (hbey k hk hdk) hslackAll
    · by_cases hge : buyerPot (rr k) (vv k) ≤ d k
      · -- retirement: `v_k = ū`, `∆_k = Ψ_k(v_k)`
        rw [innerCurveEq_of_ge hdk hge]
        exact lemma20_E1_retire ((Finset.range n).erase k) (hybridCurveEq rr vv d ub k)
          (qo := fun i => if i < k then qnew i else qold i) (qs := qs)
          hvs (hvvs k hk) (hvγs k hk) hk1' hγlt hγk (hRstep k hk) hdk (hdDs k hk) hδ0 hδ1 hκ0
          hκ1 hDs_def hρ1 hqos hqs1' hκ' (hr k hk) (hc k hk) (hr0 k hk) (hmax k hk) (hC1 k hk)
          (htop k hk) (hv1 k hk) heq hubγ' (hlam k hk) (hlin k hk)
          (le_antisymm (share_le_pot (hvub k hk) (hsel k hk hdk)) hge) (hbey k hk hdk) hslackAll
      · -- top atom: `v_k = ū`, `0 < ∆_k < Ψ_k(v_k)`
        rw [innerCurveEq_of_lt hdk (not_le.1 hge)]
        exact lemma20_E1_topeq ((Finset.range n).erase k) (hybridCurveEq rr vv d ub k)
          (qo := fun i => if i < k then qnew i else qold i) (qs := qs)
          hvs (hvvs k hk) (hvγs k hk) hk1' hγlt hγk (hRstep k hk) hdk (hdDs k hk) hδ0 hδ1 hκ0
          hκ1 hDs_def hρ1 hqos hqs1' hκ' (hr k hk) (hc k hk) (hr0 k hk) (hmax k hk) (hC1 k hk)
          (htop k hk) (hv1 k hk) heq hubγ' (hlam k hk) (hlin k hk) (not_le.1 hge)
          (hbey k hk hdk) hslackAll


/-- The monopoly quantile is determined by the odds at the monopoly price, including
when that price is the top atom of the value law. -/
theorem TopState.monopoly_quantile_eq {r : ℝ → ℝ} {lam v u : ℝ}
    (h : TopState r lam v u) : sellQuantile r v = 1 / (1 + v / lam) := by
  have hv : 0 < v := zero_lt_one.trans h.one_lt
  have hl := h.lin v ⟨hv, le_rfl⟩
  have hq := h.sell_pos
  have he := OddsCurve.odds_eq h.concave h.cont h.zero.ge hq
  rw [hl] at he
  have hden : 0 < 1 + v / lam := add_pos_of_pos_of_nonneg one_pos (div_pos hv h.lam_pos).le
  apply (eq_div_iff hden.ne').2
  have ha : (v / lam + 1) * sellQuantile r v = 1 := by
    rw [show v / lam + 1 = 1 / sellQuantile r v by linarith only [he]]
    exact one_div_mul_cancel hq.ne'
  nlinarith only [ha]

/-- Inequality (6) for every threshold in `(0,1]`, with the inclusive upper endpoint. -/
theorem TopState.virtualCDF_eq_monopoly {r : ℝ → ℝ} {lam v u x : ℝ}
    (h : TopState r lam v u) (hx : x ∈ Ioc (0 : ℝ) 1) :
    virtualCDF r x = 1 - sellQuantile r v :=
  virtualLaw_real_Iio_eq_of_le_one h.concave (sellQuantile_mem h.cont h.zero.ge v).1 h.max h.c1 hx

private theorem updatedScale_le {lam D : ℝ} (hlam : 0 ≤ lam) (hD : 0 ≤ D) :
    Real.exp (-D) * lam - (1 - Real.exp (-D)) ≤ lam := by
  have hexp : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD)
  have hmul := mul_le_mul_of_nonneg_right hexp hlam
  linarith only [hexp, hmul]

/-- For the actual update: the new monopoly quantile lies between zero and the old
quantile, and the new buyer still satisfies (6). A retirement reached by the alternative
selection uses the full old potential and contributes quantile zero. -/
theorem innerCurveEq_top_quantile_data {rr : ℕ → ℝ → ℝ} {lam vv d : ℕ → ℝ}
    {i : ℕ} {u ub : ℝ} (h : TopState (rr i) (lam i) (vv i) u)
    (hv : vv i ≤ ub) (hd : 0 ≤ d i)
    (hsel : 0 < d i → ∀ q, q < ub → d i ≤ buyerPotC (rr i) (vv i) q) :
    let rb := innerCurveEq rr vv d ub i
    let q := sellQuantile (rr i) (vv i)
    let qb := sellQuantile rb (vv i)
    0 < q ∧ q < 1 ∧ 0 ≤ qb ∧ qb ≤ q ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, virtualCDF (rr i) x = 1 - q) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, virtualCDF rb x = 1 - qb) := by
  dsimp only
  have hv0 : 0 < vv i := zero_lt_one.trans h.one_lt
  have hq := sellQuantile_pos_of_odds h.concave h.cont h.zero.ge hv0 h.lam_pos
    (h.lin (vv i) ⟨hv0, le_rfl⟩)
  refine ⟨hq, h.sell_lt_one, ?_⟩
  by_cases hp : 0 < d i
  · let mu := Real.exp (-d i) * lam i - (1 - Real.exp (-d i))
    have hmu : mu ≤ lam i := updatedScale_le h.lam_pos.le hd
    have after {rb : ℝ → ℝ} (hb : TopState rb mu (vv i) ub) :
        0 ≤ sellQuantile rb (vv i) ∧ sellQuantile rb (vv i) ≤ sellQuantile (rr i) (vv i) ∧
          (∀ x ∈ Ioc (0 : ℝ) 1, virtualCDF (rr i) x = 1 - sellQuantile (rr i) (vv i)) ∧
          (∀ x ∈ Ioc (0 : ℝ) 1, virtualCDF rb x = 1 - sellQuantile rb (vv i)) := by
      refine ⟨(sellQuantile_mem hb.cont hb.zero.ge (vv i)).1.1, ?_,
        fun _ hx => h.virtualCDF_eq_monopoly hx, fun _ hx => hb.virtualCDF_eq_monopoly hx⟩
      rw [hb.monopoly_quantile_eq, h.monopoly_quantile_eq]
      exact normalizedQuantile_le hv0.le hb.lam_pos hmu
    rcases lt_or_eq_of_le hv with hint | heq
    · have hF := hF_of_share h hp (hsel hp)
      have hrev := hrev_of_share h hp (hsel hp)
      have hlt := share_lt_pot h.concave h.cont h.zero h.one_lt hint h.lam_pos
        hF h.lin hrev hp (hsel hp)
      rw [innerCurveEq_of_lt hp hlt]
      exact after (topState_interior h hint hp (hsel hp))
    · by_cases hfull : buyerPot (rr i) (vv i) ≤ d i
      · rw [innerCurveEq_of_ge hp hfull, retired_sellQuantile hv0]
        exact ⟨le_rfl, hq.le, fun _ hx => h.virtualCDF_eq_monopoly hx,
          fun x hx => by rw [retired_virtualCDF hx.1, sub_zero]⟩
      · have hlt := lt_of_not_ge hfull
        rw [innerCurveEq_of_lt hp hlt]
        have hb : TopState (diminishCurve (rr i) (d i) ub) mu (vv i) ub := by
          rw [← heq]
          exact topState_top h hp hlt
        exact after hb
  · rw [innerCurveEq_of_nonpos (not_lt.mp hp)]
    exact ⟨hq.le, le_rfl, fun _ hx => h.virtualCDF_eq_monopoly hx,
      fun _ hx => h.virtualCDF_eq_monopoly hx⟩



/-- The quantile inputs of the ordered objective comparison, with `qs = qold`. In
particular, (7) holds for the mixed old/new family after erasing the current index,
at every threshold at least one. It also holds after filtering out retired buyers. -/
theorem orderedPass_top_quantile_inputs {n : ℕ} {rr : ℕ → ℝ → ℝ}
    {lam vv d tops : ℕ → ℝ} {ub κ : ℝ}
    (hst : ∀ i < n, TopState (rr i) (lam i) (vv i) (tops i))
    (hv : ∀ i < n, vv i ≤ ub) (hd : ∀ i < n, 0 ≤ d i)
    (hsel : ∀ i < n, 0 < d i → ∀ q, q < ub → d i ≤ buyerPotC (rr i) (vv i) q)
    (hκ : 0 < κ) (hbound : κ ≤ ∏ i ∈ Finset.range n, (1 - sellQuantile (rr i) (vv i))) :
    let q := fun i => sellQuantile (rr i) (vv i)
    let qb := fun i => sellQuantile (innerCurveEq rr vv d ub i) (vv i)
    (∀ i < n, virtualCDF (rr i) 1 = 1 - q i) ∧
    (∀ i < n, virtualCDF (innerCurveEq rr vv d ub i) 1 = 1 - qb i) ∧
    (∀ i < n, 0 ≤ qb i ∧ qb i ≤ q i ∧ q i ≤ 1) ∧
    (∀ k < n, ∀ x ≥ 1, κ ≤ ∏ i ∈ (Finset.range n).erase k,
      virtualCDF (hybridCurveEq rr vv d ub k i) x) ∧
    (∀ active ⊆ Finset.range n, κ ≤ ∏ i ∈ active, (1 - qb i)) := by
  dsimp only
  have hdata (i : ℕ) (hi : i < n) := innerCurveEq_top_quantile_data (hst i hi) (hv i hi)
    (hd i hi) (hsel i hi)
  have hq i hi : 0 ≤ sellQuantile (innerCurveEq rr vv d ub i) (vv i) ∧
      sellQuantile (innerCurveEq rr vv d ub i) (vv i) ≤ sellQuantile (rr i) (vv i) ∧
      sellQuantile (rr i) (vv i) ≤ 1 :=
    ⟨(hdata i hi).2.2.1, (hdata i hi).2.2.2.1, (hdata i hi).2.1.le⟩
  have hone : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  refine ⟨fun i hi => (hdata i hi).2.2.2.2.1 1 hone,
    fun i hi => (hdata i hi).2.2.2.2.2 1 hone, hq, ?_, ?_⟩
  · intro k _ x hx
    let z i := if i < k then sellQuantile (innerCurveEq rr vv d ub i) (vv i)
      else sellQuantile (rr i) (vv i)
    have hz : ∀ i ∈ Finset.range n, 0 ≤ z i ∧ z i ≤ sellQuantile (rr i) (vv i) ∧
        sellQuantile (rr i) (vv i) ≤ 1 := by
      intro i hi
      have h := hq i (Finset.mem_range.mp hi)
      by_cases hik : i < k
      · simpa only [z, ite_eq_left hik] using h
      · simpa only [z, ite_eq_right hik] using ⟨h.1.trans h.2.1, le_rfl, h.2.2⟩
    refine (kappa_le_product_after_update (qb := z) hκ hbound
      (Finset.erase_subset k (Finset.range n)) hz).2.trans ?_
    apply Finset.prod_le_prod₀
    · intro i hi
      have h := hz i (Finset.mem_of_mem_erase hi)
      exact sub_nonneg.mpr (h.2.1.trans h.2.2)
    · intro i hi
      have hin := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      refine le_trans ?_ (virtualCDF_monotone (hybridCurveEq rr vv d ub k i) hx)
      by_cases hik : i < k
      · rw [hybridCurveEq, ite_eq_left hik, (hdata i hin).2.2.2.2.2 1 hone]
        simp only [z, ite_eq_left hik, le_refl]
      · rw [hybridCurveEq, ite_eq_right hik, (hdata i hin).2.2.2.2.1 1 hone]
        simp only [z, ite_eq_right hik, le_refl]
  · intro active hsub
    exact (kappa_le_product_after_update hκ hbound hsub
      (fun i hi => hq i (Finset.mem_range.mp hi))).2


private theorem updated_curve_data_positive_support {rr : ℕ → ℝ → ℝ} {vv d : ℕ → ℝ} {ub lam γ : ℝ}
    {k : ℕ} (hr : ConcaveOn ℝ (Icc 0 1) (rr k))
    (hc : ContinuousOn (rr k) (Icc 0 1)) (hr0 : rr k 0 = 0)
    (hv1 : 1 < vv k) (hvub : vv k ≤ ub) (hlam : 0 < lam)
    (hF : 0 < d k → ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam)
    (hrev : 0 < d k → ∀ p ∈ Ioo (vv k) ub, p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ)
    (hcap : 0 < d k → ub ≤ γ)
    (hsel : 0 < d k → ∀ q < ub, d k ≤ buyerPotC (rr k) (vv k) q) :
    let r := innerCurveEq rr vv d ub k
    ConcaveOn ℝ (Icc 0 1) r ∧ ContinuousOn r (Icc 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ) := by
  dsimp only
  by_cases hd : 0 < d k
  · rcases lt_or_eq_of_le hvub with hlt | heq
    · have hltPot := share_lt_pot hr hc hr0 hv1 hlt hlam (hF hd) hlin (hrev hd) hd (hsel hd)
      obtain ⟨-, hdenom, hpot, -⟩ :=
        share_consequences hr hc hr0 hv1 hlt hlam (hF hd) hlin (hrev hd) hd (hsel hd)
      obtain ⟨ha, hb, -, -, -, -, -, -, hγ⟩ :=
        diminishBuyer_data hr hc hr0 hv1 hlt (hcap hd) hlam hd.le hdenom
          (hF hd) hlin (hrev hd) hpot hC1
      rw [innerCurveEq_of_lt hd hltPot]
      exact ⟨ha, hb, hγ⟩
    · by_cases hfull : buyerPot (rr k) (vv k) ≤ d k
      · rw [innerCurveEq_of_ge hd hfull]
        refine ⟨concaveOn_const 0 (convex_Icc 0 1), continuousOn_const, fun u _ => ?_⟩
        have hγ : 0 ≤ γ := by linarith [hcap hd, hvub, hv1]
        have hs : rightSlope (fun _ : ℝ => (0 : ℝ)) u = 0 := by
          exact ((hasDerivAt_const u (0 : ℝ)).hasDerivWithinAt (s := Ioi u)).derivWithin
            (uniqueDiffWithinAt_Ioi u)
        rw [hs]
        exact hγ
      · have hlin' : ∀ p ∈ Ioc 0 ub, odds (rr k) p = p / lam := by rw [← heq]; exact hlin
        have hpot := buyerPot_eq_log_of_odds hr hc hr0.ge
          (show 0 < vv k by linarith) hlam (hlin (vv k) ⟨by linarith, le_rfl⟩)
        have hdlt : d k < Real.log (1 + lam) := by rw [← hpot]; exact lt_of_not_ge hfull
        obtain ⟨ha, hb, -, -, -, -, -, -, -, -, -, -, -, hγ⟩ :=
          JQTopAtom.diminishTop_data hr hc hr0 (heq ▸ hv1) (hcap hd) hlam hd.le
            (hl_of_lt_log hlam hdlt) hlin'
        rw [innerCurveEq_of_lt hd (lt_of_not_ge hfull), ← diminishTopCurve_eq]
        exact ⟨ha, hb, hγ⟩
  · rw [innerCurveEq_of_nonpos (not_lt.mp hd)]
    exact ⟨hr, hc, htop⟩


/-- The branch-local ordered inner pass does not decrease the hybrid P1 objective.
Constraint slack at `ub` and the share balance give the local slope cap needed by the
objective bridge. The result has no objective inequality among its premises. -/
theorem orderedHybridObjective_le_positive_support {n : ℕ} {rr : ℕ → ℝ → ℝ}
    {d vv lam qold qnew qs γ : ℕ → ℝ}
    {κ γs Ds δs vs ub : ℝ}
    (hvs : 1 < vs) (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    -- the outer data
    (hγpos : ∀ k ≤ n, 1 < γ k) (hγ0 : γ 0 ≤ γs)
    (hRstep : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd0 : ∀ k < n, 0 ≤ d k) (hdDs : ∀ k < n, d k ≤ Ds)
    (hsel : ∀ k < n, 0 < d k → ∀ q, q < ub → d k ≤ buyerPotC (rr k) (vv k) q)
    (hbey : ∀ k < n, 0 < d k → ∀ p, ub < p → buyerPotC (rr k) (vv k) p ≤ d k)
    (h33 : ∀ p ∈ Ioc 1 ub, R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs)
    -- each buyer at the start of the iteration
    (hr : ∀ k < n, ConcaveOn ℝ (Icc 0 1) (rr k)) (hc : ∀ k < n, ContinuousOn (rr k) (Icc 0 1))
    (hr0 : ∀ k < n, rr k 0 = 0)
    (hmax : ∀ k < n, ∀ x ∈ Icc (0 : ℝ) 1, rr k x ≤ rr k (sellQuantile (rr k) (vv k)))
    (hC1 : ∀ k < n, ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ k < n, ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ k)
    (hv1 : ∀ k < n, 1 < vv k) (hvvs : ∀ k < n, vs ≤ vv k) (hvγs : ∀ k < n, vv k ≤ γs)
    (hvub : ∀ k < n, vv k ≤ ub) (hlam : ∀ k < n, 0 < lam k)
    (hF : ∀ k < n, 0 < d k → ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ k < n, ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam k)
    (hrev : ∀ k < n, 0 < d k → ∀ p ∈ Ioo (vv k) ub,
      p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam k))
    -- the other buyers' quantile data, inequalities (6)–(7)
    (hold1 : ∀ i < n, virtualCDF (rr i) 1 = 1 - qold i)
    (hnew1 : ∀ i < n, virtualCDF (innerCurveEq rr vv d ub i) 1 = 1 - qnew i)
    (hqold : ∀ i < n, qold i ≤ qs i) (hqnew : ∀ i < n, qnew i ≤ qs i)
    (hqs0 : ∀ i < n, 0 ≤ qs i) (hqs1 : ∀ i < n, qs i ≤ 1)
    (hκ : κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)) :
    hybridP1Objective (Finset.range n) rr (γ 0) ≤
      hybridP1Objective (Finset.range n) (innerCurveEq rr vv d ub) (γ n) := by
  have hsumR : ∀ k ≤ n, R (γ k) = R (γ 0) + ∑ i ∈ Finset.range k, d i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [hRstep k (by omega), ih (by omega), Finset.sum_range_succ]
      ring
  have hshare (i : ℕ) (hi : i < n) : d i ≤ buyerPot (rr i) ub := by
    have hub : 0 < ub := by linarith [hv1 i hi, hvub i hi]
    by_cases hpos : 0 < d i
    · rcases lt_or_eq_of_le (hvub i hi) with hlt | heq
      · have he := buyerPot_share_Ioc (hr i hi) (hc i hi) (hr0 i hi) (hv1 i hi)
          hlt (hlam i hi) (hF i hi hpos) (hlin i hi) (hrev i hi hpos) hpos (hsel i hi hpos)
          (show ub ∈ Ioc (0 : ℝ) ub from ⟨hub, le_rfl⟩)
        linarith [buyerPot_nonneg_all (diminishCurve (rr i) (d i) ub) hub.le]
      · rw [← heq]
        exact share_le_pot (hvub i hi) (hsel i hi hpos)
    · exact (not_lt.mp hpos).trans (buyerPot_nonneg_all (rr i) hub.le)
  have hcap (k : ℕ) (hk : k < n) : ub ≤ γ k := by
    have hub : 1 < ub := (hv1 k hk).trans_le (hvub k hk)
    have hle : ∑ i ∈ Finset.range k, d i ≤ ∑ i ∈ Finset.range n, buyerPot (rr i) ub := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, d i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk.le)
            (fun i hi _ => hd0 i (Finset.mem_range.mp hi))
        _ ≤ _ := Finset.sum_le_sum fun i hi => hshare i (Finset.mem_range.mp hi)
    have hsl := h33 ub ⟨hub, le_rfl⟩
    by_contra! h
    have hRlt := strictAntiOn_R (hγpos k hk.le) hub h
    rw [hsumR k hk.le] at hRlt
    linarith
  apply orderedHybridObjective_le_of_E1 hγpos hRstep hd0
  · exact fun k hk => ⟨hr k hk, hc k hk, htop k hk⟩
  · intro k hk
    exact updated_curve_data_positive_support (hr k hk) (hc k hk) (hr0 k hk) (hv1 k hk) (hvub k hk)
      (hlam k hk) (hF k hk) (hlin k hk) (hrev k hk) (hC1 k hk) (htop k hk)
      (fun _ => hcap k hk) (hsel k hk)
  · exact innerPass_le_positive_support hvs hδ0 hδ1 hκ0 hκ1 hDs_def hγpos hγ0 hRstep hd0 hdDs
      hsel hbey h33 hr hc hr0 hmax hC1 htop hv1 hvvs hvγs hvub hlam hF hlin hrev
      hold1 hnew1 hqold hqnew hqs0 hqs1 hκ


/-- One actual ordered pass on individual support tops. The old common `u` is only an
upper bound, not a promise that each buyer sells up to `u`. The total selected share
is at most the paper's step bound. All CDF and support premises of (E1) are derived. -/
theorem orderedHybridObjective_le_after_top_pass {n : ℕ} {rr : ℕ → ℝ → ℝ}
    {vv lam tops d γ : ℕ → ℝ} {u ub vs gs δ κ Ds : ℝ}
    (hvs : 1 < vs) (hgs : 1 < gs) (hvsgs : vs ≤ gs) (hδ : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hκ : 0 < κ) (hsize : Ds = (vs - 1) / (3 * gs ^ 2) * κ * δ)
    (hγ : ∀ k ≤ n, 1 < γ k) (hγs : γ 0 ≤ gs)
    (hR : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hstate : ∀ i < n, TopState (rr i) (lam i) (vv i) (tops i))
    (hvvs : ∀ i < n, vs ≤ vv i) (htops : ∀ i < n, tops i ≤ u)
    (hvub : ∀ i < n, vv i ≤ ub) (hub : ub ≤ u)
    (hd : ∀ i < n, 0 ≤ d i) (htotal : ∑ i ∈ Finset.range n, d i ≤ Ds)
    (hsel : ∀ i < n, 0 < d i → ∀ p < ub, d i ≤ buyerPotC (rr i) (vv i) p)
    (hbey : ∀ i < n, 0 < d i → ∀ p > ub, buyerPotC (rr i) (vv i) p ≤ d i)
    (hslack : ∀ p ∈ Ioc 1 u, R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δ)
    (hinit : κ ≤ ∏ i ∈ Finset.range n, (1 - sellQuantile (rr i) (vv i))) :
    hybridP1Objective (Finset.range n) rr (γ 0) ≤
        hybridP1Objective (Finset.range n) (innerCurveEq rr vv d ub) (γ n) ∧
      ∀ active ⊆ Finset.range n,
        κ ≤ ∏ i ∈ active, (1 - sellQuantile (innerCurveEq rr vv d ub i) (vv i)) := by
  let q i := sellQuantile (rr i) (vv i)
  let qb i := sellQuantile (innerCurveEq rr vv d ub i) (vv i)
  obtain ⟨hold, hnew, hquant, _, hkeep⟩ :=
    orderedPass_top_quantile_inputs hstate hvub hd hsel hκ hinit
  have hq0 (i : ℕ) (hi : i < n) : 0 ≤ q i := (hstate i hi).sell_pos.le
  have hq1 (i : ℕ) (hi : i < n) : q i ≤ 1 := (hstate i hi).sell_lt_one.le
  have hκ1 : κ ≤ 1 := hinit.trans (Finset.prod_le_one₀
    (fun i hi => sub_nonneg.mpr (hq1 i (Finset.mem_range.mp hi)))
    (fun i hi => sub_le_self 1 (hq0 i (Finset.mem_range.mp hi))))
  have hgs0 : 0 < gs := zero_lt_one.trans hgs
  have hden : 0 < 3 * gs ^ 2 := by positivity
  have hfrac : (vs - 1) / (3 * gs ^ 2) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr hgs.le) hgs0.le]
  have hDsδ : Ds ≤ δ := by
    rw [hsize]
    exact mul_le_of_le_one_left hδ.le
      ((mul_le_mul hfrac hκ1 hκ.le zero_le_one).trans_eq (one_mul 1))
  have hcap : ∀ k ≤ n, u ≤ γ k :=
    cap_le_gamma_pass (δ := δ) hγ hR hd (htotal.trans hDsδ) hslack
      (fun i _ _ hp => buyerPot_nonneg_all (rr i) hp.le)
  have hdsize (i : ℕ) (hi : i < n) : d i ≤ Ds :=
    (Finset.single_le_sum (fun j hj => hd j (Finset.mem_range.mp hj))
      (Finset.mem_range.mpr hi)).trans htotal
  refine ⟨?_, hkeep⟩
  apply orderedHybridObjective_le_positive_support (lam := lam) (vv := vv) (d := d)
    (qold := q) (qnew := qb) (qs := q) (vs := vs) (κ := κ) (γs := gs)
    hvs hδ hδle hκ hκ1 hsize hγ hγs hR hd hdsize hsel hbey
  · exact fun p hp => hslack p ⟨hp.1, hp.2.trans hub⟩
  · exact fun k hk => (hstate k hk).concave
  · exact fun k hk => (hstate k hk).cont
  · exact fun k hk => (hstate k hk).zero
  · exact fun k hk => (hstate k hk).max
  · exact fun k hk => (hstate k hk).c1
  · exact fun k hk => htop_of_cap (hstate k hk).concave (hstate k hk).zero
      (hstate k hk).cap ((htops k hk).trans (hcap k hk.le))
  · exact fun k hk => (hstate k hk).one_lt
  · exact hvvs
  · exact fun k hk => (hstate k hk).le_top.trans ((htops k hk).trans
      ((hcap 0 (Nat.zero_le n)).trans hγs))
  · exact hvub
  · exact fun k hk => (hstate k hk).lam_pos
  · exact fun k hk hp => hF_of_share (hstate k hk) hp (hsel k hk hp)
  · exact fun k hk => (hstate k hk).lin
  · exact fun k hk hp => hrev_of_share (hstate k hk) hp (hsel k hk hp)
  · exact hold
  · exact hnew
  · exact fun _ _ => le_rfl
  · exact fun i hi => (hquant i hi).2.1
  · exact hq0
  · exact hq1
  · exact hinit

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
