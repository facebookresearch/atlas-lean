/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Sequence
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OrderedHybridObjective
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OrderedPassQuantiles
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The P1 objective along the constructed finite sequence

The share allocation is the alternative selection of `Sequence`, not the greedy split
of Algorithm 3 in Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763. We enumerate an active
set increasingly, reconstruct each prefix cutoff by the inverse of `R`, and apply
Lemma 20 to the resulting pass. The objective is the hybrid P1 virtual integral,
not a claim about a mechanism-level optimum.
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw
open OddsCurve (odds)

/-- **Increasing enumeration of a finite set of natural numbers.** For `i < #s`,
`increasingEnum s i` is the element of `s` with exactly `i` smaller elements in `s`; the value
`0` for `i ≥ #s` is never used. -/
def increasingEnum (s : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < s.card then s.orderEmbOfFin rfl ⟨i, hi⟩ else 0

/-- For `i < #s`, the `i`-th element `increasingEnum s i` of `s` lies in `s`. -/
theorem increasingEnum_mem {s : Finset ℕ} {i : ℕ} (hi : i < s.card) :
    increasingEnum s i ∈ s := by
  rw [increasingEnum, dite_eq_left hi]
  exact Finset.orderEmbOfFin_mem _ _ _

/-- Summing `f` over `s` in increasing order: `∑ i < #s, f (increasingEnum s i) = ∑ i ∈ s, f i`. -/
theorem sum_range_increasingEnum (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range s.card, f (increasingEnum s i)) = ∑ i ∈ s, f i := by
  calc
    _ = ∑ i : Fin s.card, f (increasingEnum s i) := Finset.sum_range _
    _ = ∑ i : Fin s.card, f (s.orderEmbOfFin rfl i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [increasingEnum, dite_eq_left i.isLt]
    _ = ∑ i ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, f i :=
      (Finset.sum_map Finset.univ (s.orderEmbOfFin rfl).toEmbedding f).symm
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ]

/-- Multiplying `f` over `s` in increasing order:
`∏ i < #s, f (increasingEnum s i) = ∏ i ∈ s, f i`. -/
theorem prod_range_increasingEnum (s : Finset ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ Finset.range s.card, f (increasingEnum s i)) = ∏ i ∈ s, f i := by
  calc
    _ = ∏ i : Fin s.card, f (increasingEnum s i) := Finset.prod_range _
    _ = ∏ i : Fin s.card, f (s.orderEmbOfFin rfl i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [increasingEnum, dite_eq_left i.isLt]
    _ = ∏ i ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, f i :=
      (Finset.prod_map Finset.univ (s.orderEmbOfFin rfl).toEmbedding f).symm
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ]

/-- Reindexing along the increasing enumeration leaves the hybrid P1 objective unchanged: the
objective of `i ↦ r (increasingEnum s i)` over `range #s` is that of `r` over `s`. -/
theorem hybridP1Objective_range_increasingEnum (s : Finset ℕ) (r : ℕ → ℝ → ℝ) (γ : ℝ) :
    hybridP1Objective (Finset.range s.card) (fun i => r (increasingEnum s i)) γ =
      hybridP1Objective s r γ := by
  unfold hybridP1Objective
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  change 1 - (∏ i ∈ Finset.range s.card, virtualCDF (r (increasingEnum s i)) x) *
      Real.exp (-Q (max x γ)) = 1 - (∏ i ∈ s, virtualCDF (r i) x) * Real.exp (-Q (max x γ))
  rw [prod_range_increasingEnum s (fun i => virtualCDF (r i) x)]

/-- For finite sets `t ⊆ s` and real `γ`, if `r i = fun _ => 0` for every `i ∈ s` with `i ∉ t`,
then `hybridP1Objective t r γ = hybridP1Objective s r γ`. -/
theorem hybridP1Objective_filter_zero {s t : Finset ℕ} {r : ℕ → ℝ → ℝ} (γ : ℝ)
    (hst : t ⊆ s) (hz : ∀ i ∈ s, i ∉ t → r i = fun _ => 0) :
    hybridP1Objective t r γ = hybridP1Objective s r γ := by
  unfold hybridP1Objective
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have he : hybridCDFProduct t r x = hybridCDFProduct s r x := by
    unfold hybridCDFProduct
    apply Finset.prod_subset hst
    intro i hi hn
    rw [hz i hi hn, retired_virtualCDF (zero_lt_one.trans hx)]
  change 1 - hybridCDFProduct t r x * Real.exp (-Q (max x γ)) =
    1 - hybridCDFProduct s r x * Real.exp (-Q (max x γ))
  rw [he]

private theorem state_pot_pos {r : ℝ → ℝ} {lam v u : ℝ} (h : BuyerState r lam v u) :
    0 < buyerPot r v := by
  have hv : 0 < v := zero_lt_one.trans h.one_lt
  rw [buyerPot_eq_log_of_odds h.concave h.cont h.zero.ge hv h.lam_pos (h.lin v ⟨hv, le_rfl⟩)]
  exact Real.log_pos (lt_add_of_pos_right _ h.lam_pos)

private theorem absent_new_is_zero {S : SubState} {vv d : ℕ → ℝ} {δ ub : ℝ}
    (hG : Good vv δ S) (hub : ub ≤ S.u) {i : ℕ} (hi : i ∈ S.s) (hv : vv i ≤ ub)
    (hsel : 0 < d i → ∀ p < ub, d i ≤ buyerPotC (S.rr i) (vv i) p)
    (hnot : ¬ 0 < buyerPot (innerCurveEq S.rr vv d ub i) (vv i)) :
    innerCurveEq S.rr vv d ub i = fun _ => 0 := by
  have h := hG.1 i hi
  by_cases hp : 0 < d i
  · rcases lt_or_eq_of_le hv with hlt | heq
    · have hs := state_interior h hlt hub hp (hsel hp)
      have hF : ∀ p ∈ Ioo 0 ub, (valueLaw (S.rr i)).real (Iio p) < 1 :=
        fun p hpx => h.lt_one p ⟨hpx.1, hpx.2.trans_le hub⟩
      have hrev : ∀ p ∈ Ioo (vv i) ub,
          p / (1 + OddsCurve.odds (S.rr i) p) < vv i / (1 + vv i / S.lam i) :=
        fun p hpx => h.rev p ⟨hpx.1, hpx.2.trans_le hub⟩
      have hshare := share_lt_pot h.concave h.cont h.zero h.one_lt hlt h.lam_pos
        hF h.lin hrev hp (hsel hp)
      rw [innerCurveEq_of_lt hp hshare] at hnot
      exact (hnot (state_pot_pos hs)).elim
    · by_cases hfull : buyerPot (S.rr i) (vv i) ≤ d i
      · exact innerCurveEq_of_ge hp hfull
      · have hshare := lt_of_not_ge hfull
        rw [innerCurveEq_of_lt hp hshare, ← heq] at hnot
        exact (hnot (state_pot_pos (state_top h hp hshare))).elim
  · rw [innerCurveEq_of_nonpos (not_lt.mp hp)] at hnot
    exact (hnot (hG.2.1 i hi)).elim

/-- Constants `vs, gs, κ, δ, Ds` with `1 < vs`, `1 < gs`, `0 < δ ≤ 1 / 2`, `0 < κ`, and `Ds =
(vs - 1) / (3 * gs ^ 2) * κ * δ`. -/
structure ObjectiveStepMargin (vs gs κ δ Ds : ℝ) : Prop where
  vs_one : 1 < vs
  gs_one : 1 < gs
  delta_pos : 0 < δ
  delta_le : δ ≤ 1 / 2
  kappa_pos : 0 < κ
  size : Ds = (vs - 1) / (3 * gs ^ 2) * κ * δ

/-- Given `ObjectiveStepMargin vs gs κ δ Ds`, `0 < Ds`, `hG : Good vv δ S`, `hne :
S.s.Nonempty`, `vs ≤ vv i` for all `i ∈ S.s`, `S.γ ≤ gs`, and `κ ≤ ∏ i ∈ S.s, (1 - sellQuantile
(S.rr i) (vv i))`: putting `U = nextState vv Ds S hG hne hDs`, we have `hybridP1Objective S.s
S.rr S.γ ≤ hybridP1Objective U.s U.rr U.γ`, `U.γ ≤ S.γ`, `U.s ⊆ S.s`, and `κ ≤ ∏ i ∈ U.s, (1 -
sellQuantile (U.rr i) (vv i))`. -/
theorem nextState_objective {S : SubState} {vv : ℕ → ℝ} {δ Ds vs gs κ : ℝ}
    (hm : ObjectiveStepMargin vs gs κ δ Ds) (hDs : 0 < Ds)
    (hG : Good vv δ S) (hne : S.s.Nonempty)
    (hvs : ∀ i ∈ S.s, vs ≤ vv i) (hγs : S.γ ≤ gs)
    (hκ : κ ≤ ∏ i ∈ S.s, (1 - sellQuantile (S.rr i) (vv i))) :
    let U := nextState vv Ds S hG hne hDs
    hybridP1Objective S.s S.rr S.γ ≤ hybridP1Objective U.s U.rr U.γ ∧
      U.γ ≤ S.γ ∧ U.s ⊆ S.s ∧ κ ≤ ∏ i ∈ U.s, (1 - sellQuantile (U.rr i) (vv i)) := by
  let s := S.s
  let n := s.card
  let d := nextShares vv Ds S hG hne hDs
  let ub := nextTop vv Ds S hG hne hDs
  let D := stepDelta vv Ds S hne
  let U := nextState vv Ds S hG hne hDs
  let rr j := S.rr (increasingEnum s j)
  let v j := vv (increasingEnum s j)
  let lam j := S.lam (increasingEnum s j)
  let dd j := d (increasingEnum s j)
  let rb := innerCurveEq rr v dd ub
  let q j := sellQuantile (rr j) (v j)
  let qb j := sellQuantile (rb j) (v j)
  let γ j := Rinv (R S.γ + ∑ i ∈ Finset.range j, dd i)
  obtain ⟨hvk, hubu, hshares, hsum, hsel, hbey⟩ := nextShares_spec hG hne hDs
  obtain ⟨-, hvmax⟩ := topBuyer_spec vv S.s hne
  have hDle : D ≤ Ds := min_le_left _ _
  have hγ0 : 1 < S.γ := hG.2.2.1
  have hDnn : 0 ≤ D := by
    change 0 ≤ stepDelta vv Ds S hne
    rw [← hsum]
    exact Finset.sum_nonneg fun i hi => (hshares i hi).1
  have hγnn : 0 < R S.γ + D := add_pos_of_pos_of_nonneg (R_pos hγ0) hDnn
  have hUγ : U.γ ≤ S.γ := by
    change Rinv (R S.γ + D) ≤ S.γ
    rcases eq_or_lt_of_le hDnn with hzero | hpos
    · rw [← hzero, add_zero, Rinv_R hγ0]
    · have hp : R S.γ < R S.γ + D := lt_add_of_pos_right _ hpos
      have h := Rinv_lt_Rinv (R_pos hγ0) hp
      rw [Rinv_R hγ0] at h
      exact h.le
  have hsub : U.s ⊆ s := Finset.filter_subset _ _
  have hiS (j : ℕ) (hj : j < n) : increasingEnum s j ∈ s := increasingEnum_mem hj
  have hst (j : ℕ) (hj : j < n) : BuyerState (rr j) (lam j) (v j) S.u :=
    hG.1 _ (hiS j hj)
  have hd (j : ℕ) (hj : j < n) : 0 ≤ dd j := (hshares _ (hiS j hj)).1
  have hv (j : ℕ) (hj : j < n) : v j ≤ ub := (hvmax _ (hiS j hj)).trans hvk
  have hsum' : ∑ i ∈ Finset.range n, dd i = D := by
    change (∑ i ∈ Finset.range s.card, d (increasingEnum s i)) = D
    rw [sum_range_increasingEnum]
    exact hsum
  have hpref {k : ℕ} (hk : k ≤ n) : 0 ≤ ∑ j ∈ Finset.range k, dd j :=
    Finset.sum_nonneg fun j hj => hd j ((Finset.mem_range.mp hj).trans_le hk)
  have hbudget {k : ℕ} (hk : k ≤ n) : 0 < R S.γ + ∑ j ∈ Finset.range k, dd j :=
    add_pos_of_pos_of_nonneg (R_pos hγ0) (hpref hk)
  have hγpos (k : ℕ) (hk : k ≤ n) : 1 < γ k := one_lt_Rinv (hbudget hk)
  have hγstart : γ 0 = S.γ := by simp [γ, Rinv_R hγ0]
  have hγend : γ n = U.γ := by
    change Rinv (R S.γ + ∑ i ∈ Finset.range n, dd i) = Rinv (R S.γ + D)
    rw [hsum']
  have hR (k : ℕ) (hk : k < n) : R (γ (k + 1)) = R (γ k) + dd k := by
    dsimp only [γ]
    rw [R_Rinv (hbudget (Nat.succ_le_of_lt hk)), R_Rinv (hbudget hk.le), Finset.sum_range_succ]
    ring
  have hdsize (k : ℕ) (hk : k < n) : dd k ≤ Ds := by
    have h : dd k ≤ ∑ i ∈ Finset.range n, dd i :=
      Finset.single_le_sum (fun j hj => hd j (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hk)
    rw [hsum'] at h
    exact h.trans hDle
  have hqold (k : ℕ) (hk : k < n) : q k ≤ 1 := (hst k hk).sell_lt_one.le
  have hκ' : κ ≤ ∏ i ∈ Finset.range n, (1 - q i) := by
    change κ ≤ ∏ i ∈ Finset.range s.card,
      (1 - sellQuantile (S.rr (increasingEnum s i)) (vv (increasingEnum s i)))
    rw [prod_range_increasingEnum s (fun i => 1 - sellQuantile (S.rr i) (vv i))]
    exact hκ
  have hκ1 : κ ≤ 1 := hκ'.trans (Finset.prod_le_one₀
    (fun i hi => sub_nonneg.mpr (hqold i (Finset.mem_range.mp hi)))
    (fun i hi => sub_le_self _ ((sellQuantile_mem (hst i (Finset.mem_range.mp hi)).cont
      (hst i (Finset.mem_range.mp hi)).zero.ge (v i)).1.1)))
  have hDsδ : Ds ≤ δ := by
    have hvsG : vs ≤ gs := by
      obtain ⟨i, hi⟩ := hne
      have hu : S.u ≤ S.γ := cap_le_gamma S.s hγ0 (D := 0)
        (by simp) hm.delta_pos.le hG.2.2.2
        (fun j _ p hp => buyerPot_nonneg_all (S.rr j) hp.le)
      exact (hvs i hi).trans ((hG.1 i hi).le_cap.trans (hu.trans hγs))
    have hgs : 0 < gs := zero_lt_one.trans hm.gs_one
    have hs : 0 < 3 * gs ^ 2 := by positivity
    have hfrac : (vs - 1) / (3 * gs ^ 2) ≤ 1 := by
      rw [div_le_one hs]
      nlinarith [mul_nonneg (sub_nonneg.mpr hm.gs_one.le) hgs.le]
    rw [hm.size]
    exact mul_le_of_le_one_left hm.delta_pos.le
      ((mul_le_mul hfrac hκ1 hm.kappa_pos.le zero_le_one).trans_eq (one_mul 1))
  have hslack : ∀ p ∈ Ioc 1 S.u,
      R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δ := by
    intro p hp
    change R (γ 0) + ∑ i ∈ Finset.range s.card, buyerPot (S.rr (increasingEnum s i)) p ≤ R p - δ
    rw [hγstart, sum_range_increasingEnum s (fun i => buyerPot (S.rr i) p)]
    exact hG.2.2.2 p hp
  have hcap : ∀ k ≤ n, S.u ≤ γ k := by
    apply cap_le_gamma_pass (δ := δ) (Ψ := fun i p => buyerPot (rr i) p) hγpos hR hd
    · rw [hsum']
      exact hDle.trans hDsδ
    · exact hslack
    · exact fun i _ p hp => buyerPot_nonneg_all (rr i) hp.le
  have hsel' (k : ℕ) (hk : k < n) (_ : 0 < dd k) :
      ∀ p < ub, dd k ≤ buyerPotC (rr k) (v k) p := hsel _ (hiS k hk)
  have hq := orderedPass_quantile_inputs hst hv hubu hd hsel' hm.kappa_pos hκ'
  obtain ⟨hold, hnew, hquant, _, _⟩ := hq
  have hpass : hybridP1Objective (Finset.range n) rr (γ 0) ≤
      hybridP1Objective (Finset.range n) rb (γ n) := by
    apply orderedHybridObjective_le_after_pass (lam := lam) (vv := v) (d := dd)
      (qold := q) (qnew := qb) (qs := q) (vs := vs) (κ := κ) (γs := gs)
      hm.vs_one hm.delta_pos hm.delta_le hm.kappa_pos hκ1 hm.size hγpos
      (hγstart.symm ▸ hγs) hR hd hdsize hsel'
    · exact fun k hk _ => hbey _ (hiS k hk)
    · exact fun p hp => hslack p ⟨hp.1, hp.2.trans hubu⟩
    · exact fun k hk => (hst k hk).concave
    · exact fun k hk => (hst k hk).cont
    · exact fun k hk => (hst k hk).zero
    · exact fun k hk => (hst k hk).max
    · exact fun k hk => (hst k hk).c1
    · exact fun k hk => htop_of_cap (hst k hk).concave (hst k hk).zero
        (hst k hk).cap (hcap k hk.le)
    · exact fun k hk => (hst k hk).one_lt
    · exact fun k hk => hvs _ (hiS k hk)
    · exact fun k hk => (hst k hk).le_cap.trans ((hcap 0 (Nat.zero_le n)).trans
        (hγstart.symm ▸ hγs))
    · exact hv
    · exact fun k hk => (hst k hk).lam_pos
    · exact fun k hk p hp => (hst k hk).lt_one p ⟨hp.1, hp.2.trans_le hubu⟩
    · exact fun k hk => (hst k hk).lin
    · exact fun k hk p hp => (hst k hk).rev p ⟨hp.1, hp.2.trans_le hubu⟩
    · exact hold
    · exact hnew
    · exact fun _ _ => le_rfl
    · exact fun k hk => (hquant k hk).2.1
    · exact fun k hk => (hquant k hk).1.trans (hquant k hk).2.1
    · exact hqold
    · exact hκ'
  have hz (i : ℕ) (hi : i ∈ s) (hn : i ∉ U.s) : U.rr i = fun _ => 0 := by
    change innerCurveEq S.rr vv d ub i = _
    apply absent_new_is_zero hG hubu hi ((hvmax i hi).trans hvk) (fun _ => hsel i hi)
    intro hp
    exact hn (Finset.mem_filter.mpr ⟨hi, hp⟩)
  change hybridP1Objective s S.rr S.γ ≤ hybridP1Objective U.s U.rr U.γ ∧ _
  refine ⟨?_, hUγ, hsub, ?_⟩
  · change hybridP1Objective (Finset.range s.card) (fun i => S.rr (increasingEnum s i)) (γ 0) ≤
      hybridP1Objective (Finset.range s.card) (fun i => U.rr (increasingEnum s i)) (γ n) at hpass
    rw [hybridP1Objective_range_increasingEnum, hybridP1Objective_range_increasingEnum, hγstart,
      hγend] at hpass
    rw [hybridP1Objective_filter_zero U.γ hsub hz]
    exact hpass
  · apply (kappa_le_product_after_update hm.kappa_pos hκ hsub ?_).2
    intro i hi
    obtain ⟨_, h1, h2, h3, _, _⟩ := innerCurveEq_quantile_data (hG.1 i hi)
      ((hvmax i hi).trans hvk) hubu (hshares i hi).1 (hsel i hi)
    exact ⟨h2, h3, h1.le⟩

/-- Given `ObjectiveStepMargin vs gs κ δ Ds`, `0 < Ds`, `S0 : {S : SubState // Good vv δ S}`,
`vs ≤ vv i` for all `i ∈ S0.1.s`, `S0.1.γ ≤ gs`, and `κ ≤ ∏ i ∈ S0.1.s, (1 - sellQuantile
(S0.1.rr i) (vv i))`: there exists `N : ℕ` such that `U = ((stepG hDs)^[N] S0).1` satisfies `U.s
= ∅`, `N ≤ potTotal vv S0.1 / Ds + S0.1.s.card`, `R U.γ = R S0.1.γ + potTotal vv S0.1`, and
`hybridP1Objective S0.1.s S0.1.rr S0.1.γ ≤ contValue U.γ`. -/
theorem subroutine_terminal_objective {vv : ℕ → ℝ} {δ Ds vs gs κ : ℝ}
    (hm : ObjectiveStepMargin vs gs κ δ Ds) (hDs : 0 < Ds)
    (S0 : {S : SubState // Good vv δ S})
    (hvs : ∀ i ∈ S0.1.s, vs ≤ vv i) (hγs : S0.1.γ ≤ gs)
    (hκ : κ ≤ ∏ i ∈ S0.1.s, (1 - sellQuantile (S0.1.rr i) (vv i))) :
    ∃ N : ℕ, let U := ((stepG hDs)^[N] S0).1
      U.s = ∅ ∧ (N : ℝ) ≤ potTotal vv S0.1 / Ds + S0.1.s.card ∧
        R U.γ = R S0.1.γ + potTotal vv S0.1 ∧
        hybridP1Objective S0.1.s S0.1.rr S0.1.γ ≤ contValue U.γ := by
  obtain ⟨N, hN, hactive, hcount, hR⟩ := subroutine_terminates hDs S0
  let S (k : ℕ) := (stepG hDs)^[k] S0
  have hI : ∀ k ≤ N,
      hybridP1Objective S0.1.s S0.1.rr S0.1.γ ≤ hybridP1Objective (S k).1.s (S k).1.rr (S k).1.γ ∧
      (S k).1.s ⊆ S0.1.s ∧ (S k).1.γ ≤ gs ∧
      κ ≤ ∏ i ∈ (S k).1.s, (1 - sellQuantile ((S k).1.rr i) (vv i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨le_rfl, Finset.Subset.refl _, hγs, hκ⟩
    | succ k ih =>
      intro hk
      obtain ⟨hg, hs, hgs, hb⟩ := ih (by omega)
      have hne : (S k).1.s.Nonempty := hactive k (by omega)
      have he : (S (k + 1)).1 = nextState vv Ds (S k).1 (S k).2 hne hDs := by
        change (((stepG hDs)^[k.succ]) S0).1 = _
        rw [Function.iterate_succ_apply']
        exact stepG_of_nonempty hDs (S k) hne
      obtain ⟨hstep, hγstep, hsubset, hκstep⟩ := nextState_objective hm hDs
        (S k).2 hne (fun i hi => hvs i (hs hi)) hgs hb
      rw [he]
      exact ⟨hg.trans hstep, hsubset.trans hs, hγstep.trans hgs, hκstep⟩
  refine ⟨N, hN, hcount, hR, ?_⟩
  have h := (hI N le_rfl).1
  have he : (S N).1.s = ∅ := hN
  rw [he] at h
  simpa [hybridP1Objective, hybridCDFProduct, contValue] using h

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
