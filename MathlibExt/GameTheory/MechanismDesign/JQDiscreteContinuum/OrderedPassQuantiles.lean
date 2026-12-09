/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.NextState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Buyer quantiles in an ordered pass

The normalized buyer states supply (6), and the actual buyer updates increase each
failure factor used in (7). The result applies to the alternative share selection
with the stated selection inequalities. It neither defines a new state transition
nor identifies the P1 virtual objective with mechanism-level optimal revenue.
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw
open OddsCurve (odds)

/-- Given `h : BuyerState r lam v u`, `sellQuantile r v = 1 / (1 + v / lam)`. -/
theorem BuyerState.monopoly_quantile_eq {r : ℝ → ℝ} {lam v u : ℝ}
    (h : BuyerState r lam v u) : sellQuantile r v = 1 / (1 + v / lam) := by
  have hv : 0 < v := zero_lt_one.trans h.one_lt
  have hl := h.lin v ⟨hv, le_rfl⟩
  have hq := sellQuantile_pos_of_odds h.concave h.cont h.zero.ge hv h.lam_pos hl
  have he := OddsCurve.odds_eq h.concave h.cont h.zero.ge hq
  rw [hl] at he
  have hden : 0 < 1 + v / lam := add_pos_of_pos_of_nonneg one_pos (div_pos hv h.lam_pos).le
  apply (eq_div_iff hden.ne').2
  have ha : (v / lam + 1) * sellQuantile r v = 1 := by
    rw [show v / lam + 1 = 1 / sellQuantile r v by linarith only [he]]
    exact one_div_mul_cancel hq.ne'
  nlinarith only [ha]

/-- Given `h : BuyerState r lam v u` and `x ∈ (0, 1]`, `virtualCDF r x = 1 - sellQuantile r v`. -/
theorem BuyerState.virtualCDF_eq_monopoly {r : ℝ → ℝ} {lam v u x : ℝ}
    (h : BuyerState r lam v u) (hx : x ∈ Ioc (0 : ℝ) 1) :
    virtualCDF r x = 1 - sellQuantile r v :=
  virtualLaw_real_Iio_eq_of_le_one h.concave (sellQuantile_mem h.cont h.zero.ge v).1 h.max h.c1 hx

/-- For `0 ≤ v` and `0 < lam' ≤ lam`, `1 / (1 + v / lam') ≤ 1 / (1 + v / lam)`. -/
theorem normalizedQuantile_le {v lam lam' : ℝ} (hv : 0 ≤ v) (hlam' : 0 < lam')
    (hle : lam' ≤ lam) : 1 / (1 + v / lam') ≤ 1 / (1 + v / lam) := by
  have hlam := hlam'.trans_le hle
  have hp : 0 < 1 + v / lam := add_pos_of_pos_of_nonneg one_pos (div_nonneg hv hlam.le)
  apply one_div_le_one_div_of_le hp
  have hdiv := div_le_div_of_nonneg_left hv hlam' hle
  linarith only [hdiv]

private theorem updatedScale_le {lam D : ℝ} (hlam : 0 ≤ lam) (hD : 0 ≤ D) :
    Real.exp (-D) * lam - (1 - Real.exp (-D)) ≤ lam := by
  have hexp : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD)
  have hmul := mul_le_mul_of_nonneg_right hexp hlam
  linarith only [hexp, hmul]

/-- For `0 < v`, `sellQuantile (fun _ : ℝ => (0 : ℝ)) v = 0`. -/
theorem retired_sellQuantile {v : ℝ} (hv : 0 < v) :
    sellQuantile (fun _ : ℝ => (0 : ℝ)) v = 0 := by
  apply le_antisymm _ (sellQuantile_mem continuousOn_const (le_refl (0 : ℝ)) v).1.1
  refine Real.sSup_le (fun q hq => ?_) le_rfl
  have hq' : v * q ≤ 0 := hq.2
  exact nonpos_of_mul_nonpos_right hq' hv

/-- For `0 < x`, `virtualCDF (fun _ : ℝ => (0 : ℝ)) x = 1`. -/
theorem retired_virtualCDF {x : ℝ} (hx : 0 < x) :
    virtualCDF (fun _ : ℝ => (0 : ℝ)) x = 1 := by
  apply virtualCDF_eq_one_of_gt (concaveOn_const 0 (convex_Icc 0 1))
  intro w _
  have hz : rightSlope (fun _ : ℝ => (0 : ℝ)) w = 0 :=
    ((hasDerivAt_const w (0 : ℝ)).hasDerivWithinAt (s := Ioi w)).derivWithin
      (uniqueDiffWithinAt_Ioi w)
  rwa [hz]

/- For the actual update: the new monopoly quantile lies between zero and the old
quantile, and the new buyer still satisfies (6). A retirement reached by the alternative
selection uses the full old potential and contributes quantile zero. -/
theorem innerCurveEq_quantile_data {rr : ℕ → ℝ → ℝ} {lam vv d : ℕ → ℝ}
    {i : ℕ} {u ub : ℝ} (h : BuyerState (rr i) (lam i) (vv i) u)
    (hv : vv i ≤ ub) (hub : ub ≤ u) (hd : 0 ≤ d i)
    (hsel : ∀ q, q < ub → d i ≤ buyerPotC (rr i) (vv i) q) :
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
    have after {rb : ℝ → ℝ} (hb : BuyerState rb mu (vv i) ub) :
        0 ≤ sellQuantile rb (vv i) ∧ sellQuantile rb (vv i) ≤ sellQuantile (rr i) (vv i) ∧
          (∀ x ∈ Ioc (0 : ℝ) 1, virtualCDF (rr i) x = 1 - sellQuantile (rr i) (vv i)) ∧
          (∀ x ∈ Ioc (0 : ℝ) 1, virtualCDF rb x = 1 - sellQuantile rb (vv i)) := by
      refine ⟨(sellQuantile_mem hb.cont hb.zero.ge (vv i)).1.1, ?_,
        fun _ hx => h.virtualCDF_eq_monopoly hx, fun _ hx => hb.virtualCDF_eq_monopoly hx⟩
      rw [hb.monopoly_quantile_eq, h.monopoly_quantile_eq]
      exact normalizedQuantile_le hv0.le hb.lam_pos hmu
    rcases lt_or_eq_of_le hv with hint | heq
    · have hF : ∀ p ∈ Ioo 0 ub, (valueLaw (rr i)).real (Iio p) < 1 :=
        fun p hpx => h.lt_one p ⟨hpx.1, hpx.2.trans_le hub⟩
      have hrev : ∀ p ∈ Ioo (vv i) ub,
          p / (1 + odds (rr i) p) < vv i / (1 + vv i / lam i) :=
        fun p hpx => h.rev p ⟨hpx.1, hpx.2.trans_le hub⟩
      have hlt := share_lt_pot h.concave h.cont h.zero h.one_lt hint h.lam_pos
        hF h.lin hrev hp hsel
      rw [innerCurveEq_of_lt hp hlt]
      exact after (state_interior h hint hub hp hsel)
    · by_cases hfull : buyerPot (rr i) (vv i) ≤ d i
      · rw [innerCurveEq_of_ge hp hfull, retired_sellQuantile hv0]
        exact ⟨le_rfl, hq.le, fun _ hx => h.virtualCDF_eq_monopoly hx,
          fun x hx => by rw [retired_virtualCDF hx.1, sub_zero]⟩
      · have hlt := lt_of_not_ge hfull
        rw [innerCurveEq_of_lt hp hlt]
        have hb : BuyerState (diminishCurve (rr i) (d i) ub) mu (vv i) ub := by
          rw [← heq]
          exact state_top h hp hlt
        exact after hb
  · rw [innerCurveEq_of_nonpos (not_lt.mp hp)]
    exact ⟨hq.le, le_rfl, fun _ hx => h.virtualCDF_eq_monopoly hx,
      fun _ hx => h.virtualCDF_eq_monopoly hx⟩

/-- For finite sets `t ⊆ s`, `0 < κ ≤ ∏ i ∈ s, (1 - q i)`, and `0 ≤ qb i ≤ q i ≤ 1` for every `i
∈ s`, we have `0 < κ` and `κ ≤ ∏ i ∈ t, (1 - qb i)`. -/
theorem kappa_le_product_after_update {ι : Type*} {s t : Finset ι} {q qb : ι → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hbound : κ ≤ ∏ i ∈ s, (1 - q i)) (hst : t ⊆ s)
    (h : ∀ i ∈ s, 0 ≤ qb i ∧ qb i ≤ q i ∧ q i ≤ 1) :
    0 < κ ∧ κ ≤ ∏ i ∈ t, (1 - qb i) := by
  refine ⟨hκ, hbound.trans ?_⟩
  have hmono : ∏ i ∈ s, (1 - q i) ≤ ∏ i ∈ s, (1 - qb i) :=
    Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr (h i hi).2.2)
      (fun i hi => sub_le_sub_left (h i hi).2.1 1)
  refine hmono.trans ?_
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
    (fun i hi => sub_nonneg.mpr ((h i hi).2.1.trans (h i hi).2.2))
    (fun i hi _ => sub_le_self 1 (h i hi).1)

/-- For finite sets `active ⊆ s`, if `qb i = 0` for every `i ∈ s` with `i ∉ active`, then `(∏ i
∈ s, (1 - qb i)) = ∏ i ∈ active, (1 - qb i)`. -/
theorem product_failure_eq_of_retired {ι : Type*} {s active : Finset ι} {qb : ι → ℝ}
    (hsub : active ⊆ s) (hzero : ∀ i ∈ s, i ∉ active → qb i = 0) :
    (∏ i ∈ s, (1 - qb i)) = ∏ i ∈ active, (1 - qb i) := by
  symm
  exact Finset.prod_subset hsub fun i hi hn => by rw [hzero i hi hn, sub_zero]

/-- For a finite set `s` and `vv i > 0` (`i ∈ s`), letting `active = s.filter (fun i => d i ≤ 0
∨ d i < buyerPot (rr i) (vv i))`, `(∏ i ∈ s, (1 - sellQuantile (innerCurveEq rr vv d ub i) (vv
i))) = ∏ i ∈ active, (1 - sellQuantile (innerCurveEq rr vv d ub i) (vv i))`. -/
theorem failure_product_filter_survivors {s : Finset ℕ} {rr : ℕ → ℝ → ℝ}
    {vv d : ℕ → ℝ} {ub : ℝ} (hv : ∀ i ∈ s, 0 < vv i) :
    let active := s.filter (fun i => d i ≤ 0 ∨ d i < buyerPot (rr i) (vv i))
    (∏ i ∈ s, (1 - sellQuantile (innerCurveEq rr vv d ub i) (vv i))) =
      ∏ i ∈ active, (1 - sellQuantile (innerCurveEq rr vv d ub i) (vv i)) := by
  classical
  dsimp only
  apply product_failure_eq_of_retired (Finset.filter_subset _ _)
  intro i hi hn
  have h : ¬ (d i ≤ 0 ∨ d i < buyerPot (rr i) (vv i)) := fun hp =>
    hn (Finset.mem_filter.mpr ⟨hi, hp⟩)
  have hp : 0 < d i := lt_of_not_ge (fun hh => h (Or.inl hh))
  have hfull : buyerPot (rr i) (vv i) ≤ d i := le_of_not_gt (fun hh => h (Or.inr hh))
  rw [innerCurveEq_of_ge hp hfull, retired_sellQuantile (hv i hi)]

/- The quantile inputs of the ordered objective comparison, with `qs = qold`. In
particular, (7) holds for the mixed old/new family after erasing the current index,
at every threshold at least one. It also holds after filtering out retired buyers. -/
theorem orderedPass_quantile_inputs {n : ℕ} {rr : ℕ → ℝ → ℝ}
    {lam vv d : ℕ → ℝ} {u ub κ : ℝ}
    (hst : ∀ i < n, BuyerState (rr i) (lam i) (vv i) u)
    (hv : ∀ i < n, vv i ≤ ub) (hub : ub ≤ u) (hd : ∀ i < n, 0 ≤ d i)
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
  have hdata (i : ℕ) (hi : i < n) := innerCurveEq_quantile_data (hst i hi) (hv i hi) hub
    (hd i hi) (fun q hq => by
      by_cases hp : 0 < d i
      · exact hsel i hi hp q hq
      · change d i ≤ buyerPot (rr i) (max q (vv i))
        exact (not_lt.mp hp).trans (buyerPot_nonneg_all _
          ((zero_lt_one.trans (hst i hi).one_lt).le.trans (le_max_right _ _))))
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

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
