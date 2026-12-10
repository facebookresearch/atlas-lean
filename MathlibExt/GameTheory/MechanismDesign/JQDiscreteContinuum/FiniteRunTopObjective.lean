/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunObjective
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.SequenceTop
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.TopOrderedObjective
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The hybrid P1 integral along the heterogeneous sequence

The alternative share selection is the one in `SequenceTop`, not the greedy split
of Algorithm 3. This comparison uses the actual virtual integral, not a
mechanism-level optimal-revenue identity. -/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw

/-- Increasing enumeration on the valid indices; the value off the domain is immaterial. -/
private def indexT (s : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < s.card then s.orderEmbOfFin rfl ⟨i, hi⟩ else 0

private theorem indexT_mem {s : Finset ℕ} {i : ℕ} (hi : i < s.card) : indexT s i ∈ s := by
  rw [indexT, dite_eq_left hi]
  exact Finset.orderEmbOfFin_mem _ _ _

private theorem sum_indexT (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range s.card, f (indexT s i)) = ∑ i ∈ s, f i := by
  calc
    _ = ∑ i : Fin s.card, f (indexT s i) := Finset.sum_range _
    _ = ∑ i : Fin s.card, f (s.orderEmbOfFin rfl i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [indexT, dite_eq_left i.isLt]
    _ = ∑ i ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, f i :=
      (Finset.sum_map Finset.univ (s.orderEmbOfFin rfl).toEmbedding f).symm
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ]

private theorem prod_indexT (s : Finset ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ Finset.range s.card, f (indexT s i)) = ∏ i ∈ s, f i := by
  calc
    _ = ∏ i : Fin s.card, f (indexT s i) := Finset.prod_range _
    _ = ∏ i : Fin s.card, f (s.orderEmbOfFin rfl i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [indexT, dite_eq_left i.isLt]
    _ = ∏ i ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, f i :=
      (Finset.prod_map Finset.univ (s.orderEmbOfFin rfl).toEmbedding f).symm
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ]

private theorem objective_indexT (s : Finset ℕ) (r : ℕ → ℝ → ℝ) (γ : ℝ) :
    hybridP1Objective (Finset.range s.card) (fun i => r (indexT s i)) γ =
      hybridP1Objective s r γ := by
  unfold hybridP1Objective
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  change 1 - (∏ i ∈ Finset.range s.card, virtualCDF (r (indexT s i)) x) *
      Real.exp (-Q (max x γ)) = 1 - (∏ i ∈ s, virtualCDF (r i) x) * Real.exp (-Q (max x γ))
  rw [prod_indexT s (fun i => virtualCDF (r i) x)]

/-- Given `ObjectiveStepMargin vs gs κ δ Ds`, `0 < Ds`, `hG : GoodT vv δ S`, `hne :
S.s.Nonempty`, `vs ≤ vv i` for all `i ∈ S.s`, `S.γ ≤ gs`, and `κ ≤ ∏ i ∈ S.s, (1 - sellQuantile
(S.rr i) (vv i))`: putting `U = nextStateT vv Ds S hG hne hDs`, we have `hybridP1Objective S.s
S.rr S.γ ≤ hybridP1Objective U.s U.rr U.γ`, `U.γ ≤ S.γ`, `U.s ⊆ S.s`, and `κ ≤ ∏ i ∈ U.s, (1 -
sellQuantile (U.rr i) (vv i))`. -/
theorem nextStateT_objective {S : SubStateT} {vv : ℕ → ℝ} {δ Ds vs gs κ : ℝ}
    (hm : ObjectiveStepMargin vs gs κ δ Ds) (hDs : 0 < Ds)
    (hG : GoodT vv δ S) (hne : S.s.Nonempty)
    (hvs : ∀ i ∈ S.s, vs ≤ vv i) (hγs : S.γ ≤ gs)
    (hκ : κ ≤ ∏ i ∈ S.s, (1 - sellQuantile (S.rr i) (vv i))) :
    let U := nextStateT vv Ds S hG hne hDs
    hybridP1Objective S.s S.rr S.γ ≤ hybridP1Objective U.s U.rr U.γ ∧
      U.γ ≤ S.γ ∧ U.s ⊆ S.s ∧ κ ≤ ∏ i ∈ U.s, (1 - sellQuantile (U.rr i) (vv i)) := by
  let s := S.s
  let n := s.card
  let d := nextSharesT vv Ds S hG hne hDs
  let ub := nextTopT vv Ds S hG hne hDs
  let D := stepDeltaT vv Ds S hne
  let U := nextStateT vv Ds S hG hne hDs
  let rr j := S.rr (indexT s j)
  let v j := vv (indexT s j)
  let lam j := S.lam (indexT s j)
  let tops j := S.UU (indexT s j)
  let dd j := d (indexT s j)
  let rb := innerCurveEq rr v dd ub
  let q j := sellQuantile (rr j) (v j)
  let γ j := Rinv (R S.γ + ∑ i ∈ Finset.range j, dd i)
  obtain ⟨hvk, hubu, hshares, hsum, hsel, hbey⟩ := nextSharesT_spec hG hne hDs
  obtain ⟨-, hvmax⟩ := topBuyer_spec vv S.s hne
  have hDle : D ≤ Ds := min_le_left _ _
  have hγ0 : 1 < S.γ := hG.2.2.1
  have hDnn : 0 ≤ D := by
    change 0 ≤ stepDeltaT vv Ds S hne
    rw [← hsum]
    exact Finset.sum_nonneg fun i hi => (hshares i hi).1
  have hUγ : U.γ ≤ S.γ := by
    change Rinv (R S.γ + D) ≤ S.γ
    rcases eq_or_lt_of_le hDnn with hzero | hpos
    · rw [← hzero, add_zero, Rinv_R hγ0]
    · have hp : R S.γ < R S.γ + D := lt_add_of_pos_right _ hpos
      have h := Rinv_lt_Rinv (R_pos hγ0) hp
      rw [Rinv_R hγ0] at h
      exact h.le
  have hsub : U.s ⊆ s := Finset.filter_subset _ _
  have hiS (j : ℕ) (hj : j < n) : indexT s j ∈ s := indexT_mem hj
  have hst (j : ℕ) (hj : j < n) : TopState (rr j) (lam j) (v j) (tops j) :=
    (hG.1 _ (hiS j hj)).1
  have hd (j : ℕ) (hj : j < n) : 0 ≤ dd j := (hshares _ (hiS j hj)).1
  have hv (j : ℕ) (hj : j < n) : v j ≤ ub := (hvmax _ (hiS j hj)).trans hvk
  have hsum' : ∑ i ∈ Finset.range n, dd i = D := by
    change (∑ i ∈ Finset.range s.card, d (indexT s i)) = D
    rw [sum_indexT]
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
  have hκ' : κ ≤ ∏ i ∈ Finset.range n, (1 - q i) := by
    change κ ≤ ∏ i ∈ Finset.range s.card, (1 - sellQuantile (S.rr (indexT s i)) (vv (indexT s i)))
    rw [prod_indexT s (fun i => 1 - sellQuantile (S.rr i) (vv i))]
    exact hκ
  have hvsgs : vs ≤ gs := by
    obtain ⟨i, hi⟩ := hne
    have hu : S.u ≤ S.γ := cap_le_gamma S.s hγ0 (D := 0)
      (by simp) hm.delta_pos.le hG.2.2.2
      (fun j _ p hp => buyerPot_nonneg_all (S.rr j) hp.le)
    exact (hvs i hi).trans ((hG.1 i hi).1.le_top.trans
      ((hG.1 i hi).2.trans (hu.trans hγs)))
  have hslack : ∀ p ∈ Ioc 1 S.u,
      R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δ := by
    intro p hp
    change R (γ 0) + ∑ i ∈ Finset.range s.card, buyerPot (S.rr (indexT s i)) p ≤ R p - δ
    rw [hγstart, sum_indexT s (fun i => buyerPot (S.rr i) p)]
    exact hG.2.2.2 p hp
  have htotal : ∑ i ∈ Finset.range n, dd i ≤ Ds := by rw [hsum']; exact hDle
  have hpass : hybridP1Objective (Finset.range n) rr (γ 0) ≤
      hybridP1Objective (Finset.range n) rb (γ n) :=
    (orderedHybridObjective_le_after_top_pass hm.vs_one hm.gs_one hvsgs hm.delta_pos
      hm.delta_le hm.kappa_pos hm.size hγpos (hγstart.symm ▸ hγs) hR hst
      (fun j hj => hvs _ (hiS j hj)) (fun j hj => (hG.1 _ (hiS j hj)).2)
      hv hubu hd htotal (fun j hj _ => hsel _ (hiS j hj)) (fun j hj _ => hbey _ (hiS j hj))
      hslack hκ').1
  have hz (i : ℕ) (hi : i ∈ s) (hn : i ∉ U.s) : U.rr i = fun _ => 0 := by
    change innerCurveEq S.rr vv d ub i = _
    have hnot : ¬ 0 < buyerPot (innerCurveEq S.rr vv d ub i) (vv i) := fun hp =>
      hn (Finset.mem_filter.mpr ⟨hi, hp⟩)
    have hs := (hG.1 i hi).1
    rcases eq_or_lt_of_le (hshares i hi).1 with hzero | hdi
    · rw [innerCurveEq_of_nonpos hzero.symm.le] at hnot
      exact (hnot (hG.2.1 i hi)).elim
    · refine innerCurveEq_of_ge hdi (not_lt.mp fun hlt => hnot ?_)
      have he := innerCurveEq_decrement hs.concave hs.cont hs.zero hs.one_lt
        ((hvmax i hi).trans hvk) hs.lam_pos (hF_of_share hs hdi (hsel i hi)) hs.lin
        (hrev_of_share hs hdi (hsel i hi)) hdi (hsel i hi)
        (show vv i ∈ Ioc 0 ub from ⟨zero_lt_one.trans hs.one_lt, (hvmax i hi).trans hvk⟩)
      rw [he]
      exact sub_pos.mpr hlt
  change hybridP1Objective s S.rr S.γ ≤ hybridP1Objective U.s U.rr U.γ ∧ _
  refine ⟨?_, hUγ, hsub, ?_⟩
  · change hybridP1Objective (Finset.range s.card) (fun i => S.rr (indexT s i)) (γ 0) ≤
      hybridP1Objective (Finset.range s.card) (fun i => U.rr (indexT s i)) (γ n) at hpass
    rw [objective_indexT, objective_indexT, hγstart, hγend] at hpass
    rw [hybridP1Objective_filter_zero U.γ hsub hz]
    exact hpass
  · apply (kappa_le_product_after_update hm.kappa_pos hκ hsub ?_).2
    intro i hi
    obtain ⟨_, h1, h2, h3, _, _⟩ := innerCurveEq_top_quantile_data (hG.1 i hi).1
      ((hvmax i hi).trans hvk) (hshares i hi).1 (fun _ => hsel i hi)
    exact ⟨h2, h3, h1.le⟩

/-- Given `ObjectiveStepMargin vs gs κ δ Ds`, `0 < Ds`, `S0 : {S : SubStateT // GoodT vv δ S}`,
`vs ≤ vv i` for all `i ∈ S0.1.s`, `S0.1.γ ≤ gs`, and `κ ≤ ∏ i ∈ S0.1.s, (1 - sellQuantile
(S0.1.rr i) (vv i))`: there exists `N : ℕ` such that `U = ((stepGT hDs)^[N] S0).1` satisfies
`U.s = ∅`, `N ≤ potTotalT vv S0.1 / Ds + S0.1.s.card`, `R U.γ = R S0.1.γ + potTotalT vv S0.1`,
and `hybridP1Objective S0.1.s S0.1.rr S0.1.γ ≤ contValue U.γ`. -/
theorem subroutine_terminal_objectiveT {vv : ℕ → ℝ} {δ Ds vs gs κ : ℝ}
    (hm : ObjectiveStepMargin vs gs κ δ Ds) (hDs : 0 < Ds)
    (S0 : {S : SubStateT // GoodT vv δ S})
    (hvs : ∀ i ∈ S0.1.s, vs ≤ vv i) (hγs : S0.1.γ ≤ gs)
    (hκ : κ ≤ ∏ i ∈ S0.1.s, (1 - sellQuantile (S0.1.rr i) (vv i))) :
    ∃ N : ℕ, let U := ((stepGT hDs)^[N] S0).1
      U.s = ∅ ∧ (N : ℝ) ≤ potTotalT vv S0.1 / Ds + S0.1.s.card ∧
        R U.γ = R S0.1.γ + potTotalT vv S0.1 ∧
        hybridP1Objective S0.1.s S0.1.rr S0.1.γ ≤ contValue U.γ := by
  obtain ⟨N, hN, hactive, hcount, hR⟩ := subroutine_terminatesT hDs S0
  let S (k : ℕ) := (stepGT hDs)^[k] S0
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
      have he : (S (k + 1)).1 = nextStateT vv Ds (S k).1 (S k).2 hne hDs := by
        change (((stepGT hDs)^[k.succ]) S0).1 = _
        rw [Function.iterate_succ_apply']
        exact stepGTT_of_nonempty hDs (S k) hne
      obtain ⟨hstep, hγstep, hsubset, hκstep⟩ := nextStateT_objective hm hDs
        (S k).2 hne (fun i hi => hvs i (hs hi)) hgs hb
      rw [he]
      exact ⟨hg.trans hstep, hsubset.trans hs, hγstep.trans hgs, hκstep⟩
  refine ⟨N, hN, hcount, hR, ?_⟩
  have h := (hI N le_rfl).1
  have he : (S N).1.s = ∅ := hN
  rw [he] at h
  simpa [hybridP1Objective, hybridCDFProduct, contValue] using h

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
