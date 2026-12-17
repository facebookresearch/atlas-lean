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

/-- Given `h : TopState r lam v u`, `sellQuantile r v = 1 / (1 + v / lam)`. -/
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

/-- Given `h : TopState r lam v u` and `x ∈ (0, 1]`, `virtualCDF r x = 1 - sellQuantile r v`. -/
theorem TopState.virtualCDF_eq_monopoly {r : ℝ → ℝ} {lam v u x : ℝ}
    (h : TopState r lam v u) (hx : x ∈ Ioc (0 : ℝ) 1) :
    virtualCDF r x = 1 - sellQuantile r v :=
  virtualLaw_real_Iio_eq_of_le_one h.concave (sellQuantile_mem h.cont h.zero.ge v).1 h.max h.c1 hx

private theorem updatedScale_le {lam D : ℝ} (hlam : 0 ≤ lam) (hD : 0 ≤ D) :
    Real.exp (-D) * lam - (1 - Real.exp (-D)) ≤ lam := by
  have hexp : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD)
  have hmul := mul_le_mul_of_nonneg_right hexp hlam
  linarith only [hexp, hmul]

/- For the actual update: the new monopoly quantile lies between zero and the old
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



/- The quantile inputs of the ordered objective comparison, with `qs = qold`. In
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


/- One actual ordered pass on individual support tops. The old common `u` is only an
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
