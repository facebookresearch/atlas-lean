/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSupportMenuOptimum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests and counterexamples for `FiniteSupportMenuOptimum`

Tests focus on the results not covered by `FiniteSupportMenuRevenue`:
1. Zero-extension of an optimal on-`S` `IsSupportICIR` tuple off `S = {(1, 0), (1, 1)}` violates
   global truthfulness at `(2, 2) ∉ S`; compact attainment (`exists_isGreatest_supportRevenue`
   and `exists_optimal_menu_finiteSupport`) attains `3/2` over signed support tuples, finite menus,
   and full-domain `MeasurableSellingMechanism` rules while `menuRevenue 1 = 1 < 3/2`.
2. Breaking buyer indifference toward opt-out (`none`) instead of seller-favorably (`IsChoice`)
   drops revenue from `1` to `0`.
3. On `{(0, 0), (0, 1)}`, an optimal menu selecting the zero-price positive-allocation offer
   `⟨![1, 0], _, 0⟩ ≠ outsideOffer` at `(0, 0)` separates `paidChosenOffers` from `chosenOffers`:
   in `exists_optimal_menu_finiteSupport`, the fourth conjunct's strictly paid optimizer `M⋆` must
   opt out (`none`) at `(0, 0)` and exclude `freeGood0`, whereas the fifth conjunct's `chosenOffers`
   restriction `M'` retains `freeGood0` (`M⋆.offers ≠ M'.offers`) while preserving revenue `1/2`.
4. `exists_optimal_menu_of_ae_mem` attains `2H/(H + 1)` simultaneously over `Menu (Fin 2)` and
   full-domain `MeasurableSellingMechanism (additiveValue)` on `twoAxisLaw H` for every `H ≥ 1`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSupportMenuOptimum

private def v10 : Valuation (Fin 2) := ![1, 0]
private def v11 : Valuation (Fin 2) := ![1, 1]

private theorem v10_ne_v11 : v10 ≠ v11 := by
  intro h
  have h1 := congrFun h 1
  norm_num [v10, v11] at h1

private noncomputable def twoTypes : Finset (Valuation (Fin 2)) := {v10, v11}

private noncomputable def halfWeight (v : Valuation (Fin 2)) : ℝ≥0 :=
  if v = v10 ∨ v = v11 then 1 / 2 else 0

private theorem halfWeight_pos : ∀ v ∈ twoTypes, 0 < halfWeight v := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · norm_num [halfWeight]
  · rcases Finset.mem_singleton.mp hv' with rfl; norm_num [halfWeight]

private theorem halfWeight_sum : ∑ v ∈ twoTypes, halfWeight v = 1 := by
  rw [twoTypes, Finset.sum_pair v10_ne_v11]
  norm_num [halfWeight]

private noncomputable abbrev twoTypeLaw : Measure (Valuation (Fin 2)) :=
  finiteSupportLaw twoTypes halfWeight

private def unit0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
private def unit1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

private def allocGood0 : Fin 2 → Set.Icc (0 : ℝ) 1 := ![unit1, unit0]
private def allocBoth : Fin 2 → Set.Icc (0 : ℝ) 1 := ![unit1, unit1]

/-! ### 1. Non-extendability of on-`S` tuples, compact LP attainment, and `K - 1 = 1` sharpness -/

/-- Extending the optimal on-`S` tuple `((1, 0)@1, (1, 1)@2)` by `(0, 0)@0` outside `twoTypes`
satisfies `IsSupportICIR` on `twoTypes` yet fails global `dsic` at off-support type `(2, 2)`. -/
example :
    let qOn : ↥twoTypes → Fin 2 → Set.Icc (0 : ℝ) 1 :=
      fun x => if x.1 = v11 then allocBoth else allocGood0
    let pOn : ↥twoTypes → ℝ := fun x => if x.1 = v11 then 2 else 1
    let qExt : Valuation (Fin 2) → Fin 2 → Set.Icc (0 : ℝ) 1 :=
      fun v => if v = v11 then allocBoth else if v = v10 then allocGood0 else fun _ => unit0
    let pExt : Valuation (Fin 2) → ℝ :=
      fun v => if v = v11 then 2 else if v = v10 then 1 else 0
    IsSupportICIR twoTypes qOn pOn ∧
    ¬ (∀ v r : Valuation (Fin 2),
      additiveValue v (qExt r) - pExt r ≤ additiveValue v (qExt v) - pExt v) := by
  classical
  intro qOn pOn qExt pExt
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ⟨v, hv⟩ ⟨u, hu⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp [qOn, pOn]
      · rcases Finset.mem_singleton.mp hu' with rfl
        simp only [qOn, pOn, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, allocBoth, unit0,
          unit1, Fin.sum_univ_two]; norm_num [v10]
    · rcases Finset.mem_singleton.mp hv' with rfl
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp only [qOn, pOn, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, allocBoth, unit0,
          unit1, Fin.sum_univ_two]; norm_num [v11]
      · rcases Finset.mem_singleton.mp hu' with rfl; simp [qOn, pOn]
  · intro ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · simp only [qOn, pOn, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, unit0, unit1,
        Fin.sum_univ_two]; norm_num [v10]
    · rcases Finset.mem_singleton.mp hv' with rfl
      simp only [qOn, pOn, ↓reduceIte, additiveValue, allocBoth, unit1, Fin.sum_univ_two]
      norm_num [v11]
  · intro hglob
    let v22 : Valuation (Fin 2) := ![2, 2]
    have h22_11 : v22 ≠ v11 := by
      intro h; have h0 := congrFun h 0; norm_num [v22, v11] at h0
    have h22_10 : v22 ≠ v10 := by
      intro h; have h0 := congrFun h 0; norm_num [v22, v10] at h0
    have hbad := hglob v22 v11
    simp only [qExt, pExt, h22_11, h22_10, ↓reduceIte, additiveValue, allocBoth, unit0, unit1,
      Fin.sum_univ_two] at hbad
    norm_num [v22] at hbad

/-- On `twoTypes = {(1, 0), (1, 1)}`, compact LP attainment (`exists_isGreatest_supportRevenue`)
and `exists_optimal_menu_finiteSupport` attain `3/2` over signed support tuples (strictly beating
a subsidized tuple of revenue `-1/2`), over all menus, and over all full-domain
`MeasurableSellingMechanism` rules, while one-offer revenue is strictly smaller (`1 < 3/2`). -/
example :
    (∃ qSub pSub, IsSupportICIR twoTypes qSub pSub ∧
      supportRevenue twoTypes halfWeight pSub = -(1 / 2)) ∧
    menuRevenue twoTypeLaw 1 = 1 ∧
    ∃ Mstar : Menu (Fin 2),
      Mstar.offers.card ≤ 2 ∧
      (∀ e ∈ Mstar.offers, 0 < e.price) ∧
      Mstar.revenue twoTypeLaw = ENNReal.ofReal (3 / 2) ∧
      menuRevenue twoTypeLaw 1 < Mstar.revenue twoTypeLaw ∧
      (∀ m, 2 ≤ m → menuRevenue twoTypeLaw m = ENNReal.ofReal (3 / 2)) ∧
      supportRevenue twoTypes halfWeight
        (fun x => Mstar.toMeasurableSellingMechanism.payment x.1) = 3 / 2 ∧
      Mstar.toMeasurableSellingMechanism.expectedRevenue twoTypeLaw =
        (ENNReal.ofReal (3 / 2) : EReal) ∧
      IsGreatest (range fun N : MeasurableSellingMechanism (additiveValue (ι := Fin 2)) =>
        N.expectedRevenue twoTypeLaw)
        (Mstar.toMeasurableSellingMechanism.expectedRevenue twoTypeLaw) := by
  classical
  have hsub : ∃ qSub pSub, IsSupportICIR twoTypes qSub pSub ∧
      supportRevenue twoTypes halfWeight pSub = -(1 / 2) := by
    let qSub : ↥twoTypes → Fin 2 → Set.Icc (0 : ℝ) 1 :=
      fun x => if x.1 = v11 then allocGood0 else fun _ => unit0
    let pSub : ↥twoTypes → ℝ := fun x => if x.1 = v11 then 0 else -1
    refine ⟨qSub, pSub, ⟨?_, ?_⟩, ?_⟩
    · intro ⟨v, hv⟩ ⟨u, hu⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp [qSub, pSub]
        · rcases Finset.mem_singleton.mp hu' with rfl
          simp only [qSub, pSub, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, unit0, unit1,
            Fin.sum_univ_two]; norm_num [v10]
      · rcases Finset.mem_singleton.mp hv' with rfl
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp only [qSub, pSub, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, unit0, unit1,
            Fin.sum_univ_two]; norm_num [v11]
        · rcases Finset.mem_singleton.mp hu' with rfl; simp [qSub, pSub]
    · intro ⟨v, hv⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp only [qSub, pSub, v10_ne_v11, ↓reduceIte, additiveValue, unit0, Fin.sum_univ_two]
        norm_num
      · rcases Finset.mem_singleton.mp hv' with rfl
        simp only [qSub, pSub, ↓reduceIte, additiveValue, allocGood0, unit0, unit1,
          Fin.sum_univ_two]; norm_num [v11]
    · unfold supportRevenue
      rw [← Finset.attach_eq_univ,
        Finset.sum_attach twoTypes (fun v => (halfWeight v : ℝ) *
          (if v = v11 then (0 : ℝ) else -1)),
        twoTypes, Finset.sum_pair v10_ne_v11]
      norm_num [halfWeight, v10_ne_v11]
  have hb10 : bundleValue v10 = 1 := by simp [bundleValue, v10, Fin.sum_univ_two]
  have hb11 : bundleValue v11 = 2 := by norm_num [bundleValue, v11, Fin.sum_univ_two]
  have hposted : ∀ t : ℝ≥0, postedRevenue twoTypeLaw t ≤ 1 := by
    intro t
    have hm : MeasurableSet {v : Valuation (Fin 2) | t ≤ bundleValue v} := by
      apply measurableSet_le measurable_const
      exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    rw [postedRevenue, ← lintegral_indicator_const hm, lintegral_finiteSupportLaw,
      twoTypes, Finset.sum_pair v10_ne_v11]
    by_cases ht1 : t ≤ 1
    · have h10 : v10 ∈ {v : Valuation (Fin 2) | t ≤ bundleValue v} := by simpa [hb10] using ht1
      have h11 : v11 ∈ {v : Valuation (Fin 2) | t ≤ bundleValue v} := by
        simpa [hb11] using ht1.trans (by norm_num)
      simp only [Set.indicator_of_mem h10, Set.indicator_of_mem h11, halfWeight, true_or, or_true,
        ↓reduceIte]
      have hsum : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * t + ((1 / 2 : ℝ≥0) : ℝ≥0∞) * t = t := by
        rw [← add_mul, ← ENNReal.coe_add]
        norm_num
      rw [hsum]
      exact_mod_cast ht1
    · have h10 : v10 ∉ {v : Valuation (Fin 2) | t ≤ bundleValue v} := by simpa [hb10] using ht1
      by_cases ht2 : t ≤ 2
      · have h11 : v11 ∈ {v : Valuation (Fin 2) | t ≤ bundleValue v} := by simpa [hb11] using ht2
        simp only [Set.indicator_of_notMem h10, Set.indicator_of_mem h11, mul_zero, zero_add,
          halfWeight, or_true, ↓reduceIte, ← ENNReal.coe_mul]
        exact ENNReal.coe_le_one_iff.mpr (by
          have : (t : ℝ) ≤ 2 := by exact_mod_cast ht2
          exact_mod_cast (by linarith : (1 / 2 : ℝ) * (t : ℝ) ≤ 1))
      · have h11 : v11 ∉ {v : Valuation (Fin 2) | t ≤ bundleValue v} := by simpa [hb11] using ht2
        simp [Set.indicator_of_notMem h10, Set.indicator_of_notMem h11]
  have hmenu1 : menuRevenue twoTypeLaw 1 = 1 := by
    rw [menuRevenue_one]
    apply le_antisymm (iSup_le hposted)
    refine le_iSup_of_le (1 : ℝ≥0) ?_
    have hm : MeasurableSet {v : Valuation (Fin 2) | (1 : ℝ≥0) ≤ bundleValue v} := by
      apply measurableSet_le measurable_const
      exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    rw [postedRevenue, ← lintegral_indicator_const hm, lintegral_finiteSupportLaw,
      twoTypes, Finset.sum_pair v10_ne_v11]
    have h10 : v10 ∈ {v : Valuation (Fin 2) | (1 : ℝ≥0) ≤ bundleValue v} := by simp [hb10]
    have h11 : v11 ∈ {v : Valuation (Fin 2) | (1 : ℝ≥0) ≤ bundleValue v} := by
      rw [mem_ofPred_eq, hb11]; norm_num
    simp only [Set.indicator_of_mem h10, Set.indicator_of_mem h11, halfWeight, true_or, or_true,
      ↓reduceIte, ENNReal.coe_one, mul_one, ← ENNReal.coe_add]
    norm_num
  have hcard2 : twoTypes.card = 2 := Finset.card_pair v10_ne_v11
  obtain ⟨_, _, _, ⟨Mstar, hcard, hpos, _, hmenuRev, hgreat_sup, hgreat_full⟩, _⟩ :=
    exists_optimal_menu_finiteSupport halfWeight_pos halfWeight_sum
  -- Witness achieving 3/2 in IsSupportICIR
  let qFull : ↥twoTypes → Fin 2 → Set.Icc (0 : ℝ) 1 :=
    fun x => if x.1 = v11 then allocBoth else allocGood0
  let pFull : ↥twoTypes → ℝ := fun x => if x.1 = v11 then 2 else 1
  have hFull_icir : IsSupportICIR twoTypes qFull pFull := by
    refine ⟨?_, ?_⟩
    · intro ⟨v, hv⟩ ⟨u, hu⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp [qFull, pFull]
        · rcases Finset.mem_singleton.mp hu' with rfl
          simp only [qFull, pFull, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, allocBoth,
            unit0, unit1, Fin.sum_univ_two]; norm_num [v10]
      · rcases Finset.mem_singleton.mp hv' with rfl
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp only [qFull, pFull, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, allocBoth,
            unit0, unit1, Fin.sum_univ_two]; norm_num [v11]
        · rcases Finset.mem_singleton.mp hu' with rfl; simp [qFull, pFull]
    · intro ⟨v, hv⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp only [qFull, pFull, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, unit0,
          unit1, Fin.sum_univ_two]; norm_num [v10]
      · rcases Finset.mem_singleton.mp hv' with rfl
        simp only [qFull, pFull, ↓reduceIte, additiveValue, allocBoth, unit1, Fin.sum_univ_two]
        norm_num [v11]
  have hFull_rev : supportRevenue twoTypes halfWeight pFull = 3 / 2 := by
    unfold supportRevenue
    rw [← Finset.attach_eq_univ,
      Finset.sum_attach twoTypes (fun v => (halfWeight v : ℝ) *
        (if v = v11 then (2 : ℝ) else 1)),
      twoTypes, Finset.sum_pair v10_ne_v11]
    norm_num [halfWeight, v10_ne_v11]
  have hlb_sup : 3 / 2 ≤ supportRevenue twoTypes halfWeight
      (fun x => Mstar.toMeasurableSellingMechanism.payment x.1) :=
    hFull_rev ▸ hgreat_sup.2 ⟨qFull, pFull, hFull_icir, rfl⟩
  obtain ⟨_, pW, hW_icir, hW_eq⟩ := hgreat_sup.1
  simp only [Menu.toMeasurableSellingMechanism_payment] at hlb_sup hW_eq ⊢
  have hub_sup : supportRevenue twoTypes halfWeight
      (fun x => (price (Mstar.select x.1) : ℝ)) ≤ 3 / 2 := by
    rw [hW_eq]
    unfold supportRevenue
    have hle_bv : ∑ x : ↥twoTypes, (halfWeight x.1 : ℝ) * pW x ≤
        ∑ x : ↥twoTypes, (halfWeight x.1 : ℝ) * (bundleValue x.1 : ℝ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (payment_le_bundleValue_of_isSupportICIR hW_icir x) (NNReal.coe_nonneg _)
    have hbv_sum : ∑ x : ↥twoTypes, (halfWeight x.1 : ℝ) * (bundleValue x.1 : ℝ) = 3 / 2 := by
      rw [← Finset.attach_eq_univ,
        Finset.sum_attach twoTypes (fun v => (halfWeight v : ℝ) * (bundleValue v : ℝ)),
        twoTypes, Finset.sum_pair v10_ne_v11, hb10, hb11]
      norm_num [halfWeight]
    linarith
  have hsup_eq : supportRevenue twoTypes halfWeight
      (fun x => (price (Mstar.select x.1) : ℝ)) = 3 / 2 := le_antisymm hub_sup hlb_sup
  have hMstar_rev : Mstar.revenue twoTypeLaw = ENNReal.ofReal (3 / 2) := by
    rw [twoTypeLaw, Mstar.revenue_finiteSupportLaw]
    have hcoe : (↑(∑ v ∈ twoTypes, halfWeight v * price (Mstar.select v) : ℝ≥0) : ℝ) = 3 / 2 := by
      rw [← hsup_eq]
      unfold supportRevenue
      rw [← Finset.attach_eq_univ,
        Finset.sum_attach twoTypes (fun v => (halfWeight v : ℝ) * (price (Mstar.select v) : ℝ))]
      simp [NNReal.coe_sum, NNReal.coe_mul]
    rw [← hcoe, ENNReal.ofReal_coe_nnreal]
  have hlt_1 : menuRevenue twoTypeLaw 1 < Mstar.revenue twoTypeLaw := by
    rw [hmenu1, hMstar_rev, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  refine ⟨hsub, hmenu1, Mstar, hcard.trans_eq hcard2, hpos, hMstar_rev, hlt_1,
    fun m hm => (hmenuRev m (hcard2.symm ▸ hm)).trans hMstar_rev, hsup_eq, ?_, hgreat_full⟩
  rw [Mstar.toMeasurableSellingMechanism_expectedRevenue, hMstar_rev]

/-- Even under zero weights (`w = 0`), `exists_optimal_menu_card_le` produces a menu of at most
`S.card` strictly paid offers (hence `outsideOffer ∉ Mstar.offers`) attaining `0`. -/
example :
    ∃ Mstar : Menu (Fin 2),
      Mstar.offers.card ≤ twoTypes.card ∧
      (∀ e ∈ Mstar.offers, 0 < e.price) ∧
      outsideOffer ∉ Mstar.offers ∧
      Mstar.revenue (finiteSupportLaw twoTypes 0) = 0 := by
  obtain ⟨Mstar, hcard, hpos, _, _, _⟩ := exists_optimal_menu_card_le twoTypes 0
  have hout : outsideOffer ∉ Mstar.offers := fun hm => (lt_irrefl (0 : ℝ≥0)) (hpos _ hm)
  have hrev : Mstar.revenue (finiteSupportLaw twoTypes 0) = 0 := by
    rw [Mstar.revenue_finiteSupportLaw]
    simp
  exact ⟨Mstar, hcard, hpos, hout, hrev⟩

/-- `exists_isGreatest_supportRevenue` maximizes the `w`-weighted sum directly, and for unnormalized
weight `w = const 2` on `{v10}` the maximum weighted sum is `2` (twice the payment `1`).
-/
example :
    (∃ qOpt pOpt, IsSupportICIR twoTypes qOpt pOpt ∧ (∀ x : ↥twoTypes, 0 ≤ pOpt x) ∧
      supportRevenue twoTypes halfWeight pOpt = 3 / 2) ∧
    (∃ q2 p2, IsSupportICIR ({v10} : Finset (Valuation (Fin 2))) q2 p2 ∧
      (∀ x : ↥({v10} : Finset (Valuation (Fin 2))), 0 ≤ p2 x) ∧
      IsGreatest {R : ℝ | ∃ q p, IsSupportICIR ({v10} : Finset (Valuation (Fin 2))) q p ∧
        R = supportRevenue ({v10} : Finset (Valuation (Fin 2))) (fun _ => 2) p} 2 ∧
      supportRevenue ({v10} : Finset (Valuation (Fin 2))) (fun _ => 2) p2 = 2) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨qOpt, pOpt, hicir, hnn, hgreat⟩ := exists_isGreatest_supportRevenue twoTypes halfWeight
    let qFull : ↥twoTypes → Fin 2 → Set.Icc (0 : ℝ) 1 :=
      fun x => if x.1 = v11 then allocBoth else allocGood0
    let pFull : ↥twoTypes → ℝ := fun x => if x.1 = v11 then 2 else 1
    have hFull : IsSupportICIR twoTypes qFull pFull := by
      refine ⟨?_, ?_⟩
      · intro ⟨v, hv⟩ ⟨u, hu⟩
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rcases Finset.mem_insert.mp hu with rfl | hu'
          · simp [qFull, pFull]
          · rcases Finset.mem_singleton.mp hu' with rfl
            simp only [qFull, pFull, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, allocBoth,
              unit0, unit1, Fin.sum_univ_two]; norm_num [v10]
        · rcases Finset.mem_singleton.mp hv' with rfl
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · simp only [qFull, pFull, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, allocBoth,
              unit0, unit1, Fin.sum_univ_two]; norm_num [v11]
          · rcases Finset.mem_singleton.mp hu' with rfl; simp [qFull, pFull]
      · intro ⟨v, hv⟩
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp only [qFull, pFull, v10_ne_v11, ↓reduceIte, additiveValue, allocGood0, unit0,
            unit1, Fin.sum_univ_two]; norm_num [v10]
        · rcases Finset.mem_singleton.mp hv' with rfl
          simp only [qFull, pFull, ↓reduceIte, additiveValue, allocBoth, unit1, Fin.sum_univ_two]
          norm_num [v11]
    have hFull_rev : supportRevenue twoTypes halfWeight pFull = 3 / 2 := by
      unfold supportRevenue
      rw [← Finset.attach_eq_univ,
        Finset.sum_attach twoTypes (fun v => (halfWeight v : ℝ) *
          (if v = v11 then (2 : ℝ) else 1)),
        twoTypes, Finset.sum_pair v10_ne_v11]
      norm_num [halfWeight, v10_ne_v11]
    have hlb : 3 / 2 ≤ supportRevenue twoTypes halfWeight pOpt :=
      hFull_rev ▸ hgreat.2 ⟨qFull, pFull, hFull, rfl⟩
    have hub : supportRevenue twoTypes halfWeight pOpt ≤ 3 / 2 := by
      unfold supportRevenue
      have hle : ∑ x : ↥twoTypes, (halfWeight x.1 : ℝ) * pOpt x ≤
          ∑ x : ↥twoTypes, (halfWeight x.1 : ℝ) * (bundleValue x.1 : ℝ) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (payment_le_bundleValue_of_isSupportICIR hicir x) (NNReal.coe_nonneg _)
      have hbv : ∑ x : ↥twoTypes, (halfWeight x.1 : ℝ) * (bundleValue x.1 : ℝ) = 3 / 2 := by
        rw [← Finset.attach_eq_univ,
          Finset.sum_attach twoTypes (fun v => (halfWeight v : ℝ) * (bundleValue v : ℝ)),
          twoTypes, Finset.sum_pair v10_ne_v11]
        norm_num [halfWeight, bundleValue, v10, v11, Fin.sum_univ_two]
      linarith
    exact ⟨qOpt, pOpt, hicir, hnn, le_antisymm hub hlb⟩
  · let S1 : Finset (Valuation (Fin 2)) := {v10}
    obtain ⟨q2, p2, hicir2, hnn2, hgreat2⟩ :=
      exists_isGreatest_supportRevenue S1 (fun _ => 2)
    let qW : ↥S1 → Fin 2 → Set.Icc (0 : ℝ) 1 := fun _ => allocGood0
    let pW : ↥S1 → ℝ := fun _ => 1
    have hW : IsSupportICIR S1 qW pW := by
      refine ⟨fun _ _ => le_rfl, fun ⟨v, hv⟩ => ?_⟩
      rcases Finset.mem_singleton.mp hv with rfl
      simp [additiveValue, qW, pW, allocGood0, unit0, unit1, v10, Fin.sum_univ_two]
    have hW_rev : supportRevenue S1 (fun _ => 2) pW = 2 := by
      unfold supportRevenue
      rw [← Finset.attach_eq_univ]
      simp [S1, pW]
    have hlb2 : 2 ≤ supportRevenue S1 (fun _ => 2) p2 :=
      hW_rev ▸ hgreat2.2 ⟨qW, pW, hW, rfl⟩
    have hub2 : supportRevenue S1 (fun _ => 2) p2 ≤ 2 := by
      unfold supportRevenue
      have hle : ∑ x : ↥S1, ((2 : ℝ≥0) : ℝ) * p2 x ≤
          ∑ x : ↥S1, ((2 : ℝ≥0) : ℝ) * (bundleValue x.1 : ℝ) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (payment_le_bundleValue_of_isSupportICIR hicir2 x) (by positivity)
      have hbv : ∑ x : ↥S1, ((2 : ℝ≥0) : ℝ) * (bundleValue x.1 : ℝ) = 2 := by
        rw [← Finset.attach_eq_univ,
          Finset.sum_attach S1 (fun v => ((2 : ℝ≥0) : ℝ) * (bundleValue v : ℝ))]
        simp [S1, bundleValue, v10, Fin.sum_univ_two]
      linarith
    have heq2 : supportRevenue S1 (fun _ => 2) p2 = 2 := le_antisymm hub2 hlb2
    exact ⟨q2, p2, hicir2, hnn2, heq2 ▸ hgreat2, heq2⟩

/-! ### 2. Buyer-favorable tie-breaking loses revenue (`0 < 1`) -/

private def offerGood0 : Offer (Fin 2) where
  allocation := ![1, 0]
  allocation_le_one i := by fin_cases i <;> norm_num
  price := 1

/-- On `{offerGood0}`, opting out (`none`) maximizes utility for both `v10` and `v11` (`0 = 0`)
and yields revenue `0`, whereas every seller-favorable `Menu` (`IsChoice`) earns `1`. -/
example :
    (∀ v ∈ twoTypes, ∀ d, Available ({offerGood0} : Finset (Offer (Fin 2))) d →
      utility v d ≤ utility v none) ∧
    (∑ v ∈ twoTypes, halfWeight v * price (none : Option (Offer (Fin 2)))) = 0 ∧
    (∀ M : Menu (Fin 2), M.offers = {offerGood0} → M.revenue twoTypeLaw = 1) := by
  refine ⟨?_, by simp [price], ?_⟩
  · intro v hv d hd
    cases d with
    | none => exact le_rfl
    | some e =>
      rw [Available, Finset.mem_singleton] at hd; subst hd
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · norm_num [utility, offerGood0, v10, Fin.sum_univ_two]
      · rcases Finset.mem_singleton.mp hv' with rfl
        norm_num [utility, offerGood0, v11, Fin.sum_univ_two]
  · intro M hM
    have hsel : ∀ v ∈ twoTypes, M.select v = some offerGood0 := by
      intro v hv
      have hc := M.isChoice v
      have hav : Available M.offers (some offerGood0) := by
        rw [hM]; exact Finset.mem_singleton_self _
      have hgood := hc.2 (some offerGood0) hav
      have hu0 : utility v (some offerGood0) = 0 := by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · norm_num [utility, offerGood0, v10, Fin.sum_univ_two]
        · rcases Finset.mem_singleton.mp hv' with rfl
          norm_num [utility, offerGood0, v11, Fin.sum_univ_two]
      cases hs : M.select v with
      | none =>
        rw [hs] at hgood
        have hp := hgood.2 (hu0.trans (by simp [utility]))
        norm_num [price, offerGood0] at hp
      | some e =>
        have he := hc.1
        rw [hs, hM] at he
        exact congrArg some (Finset.mem_singleton.mp he)
    rw [twoTypeLaw, M.revenue_finiteSupportLaw, twoTypes, Finset.sum_pair v10_ne_v11,
      hsel v10 (Finset.mem_insert_self _ _),
      hsel v11 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    norm_num [halfWeight, price, offerGood0, ← ENNReal.coe_one]

/-! ### 3. Strictly paid optimizer vs free non-outside `chosenOffers` optimizer -/

private def w00 : Valuation (Fin 2) := ![0, 0]
private def w01 : Valuation (Fin 2) := ![0, 1]

private theorem w00_ne_w01 : w00 ≠ w01 := by
  intro h; have h1 := congrFun h 1; norm_num [w00, w01] at h1

private noncomputable def zeroCarrier : Finset (Valuation (Fin 2)) := {w00, w01}

private noncomputable def zeroWeight (v : Valuation (Fin 2)) : ℝ≥0 :=
  if v = w00 ∨ v = w01 then 1 / 2 else 0

private theorem zeroWeight_pos : ∀ v ∈ zeroCarrier, 0 < zeroWeight v := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · norm_num [zeroWeight]
  · rcases Finset.mem_singleton.mp hv' with rfl; norm_num [zeroWeight]

private theorem zeroWeight_sum : ∑ v ∈ zeroCarrier, zeroWeight v = 1 := by
  rw [zeroCarrier, Finset.sum_pair w00_ne_w01]
  norm_num [zeroWeight]

private def freeGood0 : Offer (Fin 2) where
  allocation := ![1, 0]
  allocation_le_one i := by fin_cases i <;> norm_num
  price := 0

private def good1At1 : Offer (Fin 2) where
  allocation := ![0, 1]
  allocation_le_one i := by fin_cases i <;> norm_num
  price := 1

private theorem freeGood0_ne_outsideOffer : freeGood0 ≠ outsideOffer := by
  intro h
  have ha := congrFun (congrArg Offer.allocation h) 0
  norm_num [freeGood0, outsideOffer] at ha

/-- On `{(0, 0), (0, 1)}`, `exists_optimal_menu_finiteSupport` simultaneously yields:
(i) a strictly paid optimizer `M⋆` (fourth conjunct) that must opt out at `(0, 0)` (`M⋆.select w00 =
none`) and exclude `freeGood0`, attaining `1/2`, and
(ii) for an optimal menu `M` selecting `freeGood0` (`price = 0`, `≠ outsideOffer`) at `(0, 0)` and
`good1At1` at `(0, 1)` (`paidChosenOffers M zeroCarrier ≠ chosenOffers M zeroCarrier`), a
`chosenOffers` restriction `M'` (fifth conjunct) that retains `freeGood0` (`M⋆.offers ≠ M'.offers`),
preserves utilities on `zeroCarrier`, and certifies `M'.revenue = ENNReal.ofReal (1 / 2)` directly
from `M'.revenue = M.revenue`. -/
example :
    let μ := finiteSupportLaw zeroCarrier zeroWeight
    zeroCarrier.Nonempty ∧
    IsProbabilityMeasure μ ∧
    (∀ v ∈ zeroCarrier, 0 < μ {v}) ∧
    ∃ (Mstar M M' : Menu (Fin 2)),
      Mstar.offers.card ≤ zeroCarrier.card ∧
      (∀ e ∈ Mstar.offers, 0 < e.price) ∧
      Mstar.select w00 = none ∧
      freeGood0 ∉ Mstar.offers ∧
      Mstar.revenue μ = ENNReal.ofReal (1 / 2) ∧
      Mstar.offers ≠ M'.offers ∧
      (∀ N : Menu (Fin 2), N.revenue μ ≤ M.revenue μ) ∧
      paidChosenOffers M zeroCarrier ≠ chosenOffers M zeroCarrier ∧
      ¬ (∀ e ∈ chosenOffers M zeroCarrier, 0 < e.price) ∧
      M'.offers = chosenOffers M zeroCarrier ∧
      M'.offers.card ≤ zeroCarrier.card ∧
      outsideOffer ∉ M'.offers ∧
      (∀ v ∈ zeroCarrier, utility v (M'.select v) = utility v (M.select v)) ∧
      M'.revenue μ = ENNReal.ofReal (1 / 2) ∧
      (∀ N : Menu (Fin 2), N.revenue μ ≤ M'.revenue μ) := by
  classical
  intro μ
  obtain ⟨hne, hprob, hpos_atom, ⟨Mstar, hMs_card, hMs_pos, hMs_great, _, _, _⟩, hrest⟩ :=
    exists_optimal_menu_finiteSupport zeroWeight_pos zeroWeight_sum
  obtain ⟨B, hB⟩ := exists_menu_with_offers ({freeGood0, good1At1} : Finset (Offer (Fin 2)))
  have hmeas00 : MeasurableSet ({w00} : Set (Valuation (Fin 2))) := MeasurableSet.singleton w00
  let M : Menu (Fin 2) := {
    offers := {freeGood0, good1At1}
    select := ({w00} : Set (Valuation (Fin 2))).piecewise (fun _ => some freeGood0) B.select
    isChoice := by
      intro v
      by_cases hv : v ∈ ({w00} : Set (Valuation (Fin 2)))
      · rw [Set.piecewise_eq_of_mem _ _ _ hv, Set.mem_singleton_iff.mp hv]
        refine ⟨Finset.mem_insert_self _ _, fun d hd => ?_⟩
        cases d with
        | none => norm_num [utility, price, freeGood0, w00, Fin.sum_univ_two]
        | some e =>
          rcases Finset.mem_insert.mp hd with rfl | he'
          · exact ⟨le_rfl, fun _ => le_rfl⟩
          · rw [Finset.mem_singleton.mp he']
            refine ⟨by norm_num [utility, freeGood0, good1At1, w00, Fin.sum_univ_two],
              fun heq => ?_⟩
            exfalso
            norm_num [utility, freeGood0, good1At1, w00, Fin.sum_univ_two] at heq
      · rw [Set.piecewise_eq_of_notMem _ _ _ hv, ← hB]
        exact B.isChoice v
    measurable_fiber := by
      intro e
      by_cases he : freeGood0 = e
      · subst e
        have hf : {v | ({w00} : Set (Valuation (Fin 2))).piecewise
            (fun _ => some freeGood0) B.select v = some freeGood0} =
            {w00} ∪ {v | B.select v = some freeGood0} := by
          ext v; by_cases hv : v = w00 <;> simp [Set.piecewise, hv]
        rw [hf]
        exact hmeas00.union (B.measurable_fiber freeGood0)
      · have hf : {v | ({w00} : Set (Valuation (Fin 2))).piecewise
            (fun _ => some freeGood0) B.select v = some e} =
            {w00}ᶜ ∩ {v | B.select v = some e} := by
          ext v; by_cases hv : v = w00 <;> simp [Set.piecewise, hv, he]
        rw [hf]
        exact hmeas00.compl.inter (B.measurable_fiber e) }
  have hsel00 : M.select w00 = some freeGood0 := by
    dsimp only [M]
    exact Set.piecewise_eq_of_mem _ _ _ (Set.mem_singleton w00)
  have hsel01 : M.select w01 = some good1At1 := by
    have hne01 : w01 ∉ ({w00} : Set (Valuation (Fin 2))) := w00_ne_w01.symm
    dsimp only [M]
    rw [Set.piecewise_eq_of_notMem _ _ _ hne01]
    have hc := B.isChoice w01
    rw [hB] at hc
    have hg := hc.2 (some good1At1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hug : utility w01 (some good1At1) = 0 := by
      norm_num [utility, good1At1, w01, Fin.sum_univ_two]
    cases hs : B.select w01 with
    | none =>
      rw [hs] at hg
      have hp := hg.2 (hug.trans (by simp [utility]))
      norm_num [price, good1At1] at hp
    | some e =>
      have he := hc.1
      rw [hs] at he hg
      rcases Finset.mem_insert.mp he with rfl | he'
      · have hp := hg.2 (hug.trans (by norm_num [utility, freeGood0, w01, Fin.sum_univ_two]))
        norm_num [price, freeGood0, good1At1] at hp
      · rw [Finset.mem_singleton.mp he']
  have hM_rev : M.revenue μ = ENNReal.ofReal (1 / 2) := by
    rw [M.revenue_finiteSupportLaw, zeroCarrier, Finset.sum_pair w00_ne_w01, hsel00, hsel01]
    norm_num [zeroWeight, price, freeGood0, good1At1, ← ENNReal.ofReal_coe_nnreal]
  have hM_opt : ∀ N : Menu (Fin 2), N.revenue μ ≤ M.revenue μ := by
    intro N
    rw [N.revenue_finiteSupportLaw, hM_rev, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have hNicir : IsSupportICIR zeroCarrier
        (fun x => N.toMeasurableSellingMechanism.alloc x.1)
        (fun x => N.toMeasurableSellingMechanism.payment x.1) :=
      ⟨fun x y => N.toMeasurableSellingMechanism.dsic x.1 y.1,
        fun x => N.toMeasurableSellingMechanism.ir x.1⟩
    have hp00_r := payment_le_bundleValue_of_isSupportICIR hNicir
      ⟨w00, Finset.mem_insert_self _ _⟩
    have hp01_r := payment_le_bundleValue_of_isSupportICIR hNicir
      ⟨w01, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    simp only [Menu.toMeasurableSellingMechanism_payment] at hp00_r hp01_r
    have hbw00 : (bundleValue w00 : ℝ) = 0 := by simp [bundleValue, w00, Fin.sum_univ_two]
    have hbw01 : (bundleValue w01 : ℝ) = 1 := by simp [bundleValue, w01, Fin.sum_univ_two]
    rw [hbw00] at hp00_r
    rw [hbw01] at hp01_r
    rw [zeroCarrier, Finset.sum_pair w00_ne_w01]
    simp only [NNReal.coe_add, NNReal.coe_mul, zeroWeight, true_or, or_true, ↓reduceIte]
    norm_num
    linarith
  have hmem_chosen : freeGood0 ∈ chosenOffers M zeroCarrier :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, freeGood0_ne_outsideOffer,
      w00, Finset.mem_insert_self _ _, hsel00⟩
  have hnot_paid : freeGood0 ∉ paidChosenOffers M zeroCarrier := by
    intro hm
    have hp := paidChosenOffers_price_pos hm
    norm_num [freeGood0] at hp
  have hne_sets : paidChosenOffers M zeroCarrier ≠ chosenOffers M zeroCarrier :=
    fun heq => hnot_paid (heq ▸ hmem_chosen)
  have hnot_all_pos : ¬ (∀ e ∈ chosenOffers M zeroCarrier, 0 < e.price) := by
    intro hall
    have hp := hall freeGood0 hmem_chosen
    norm_num [freeGood0] at hp
  obtain ⟨M', hM'_off, hM'_card, hM'_out, hM'_util, hM'_rev_eq, hM'_opt⟩ := hrest M hM_opt
  have hMs_sel00 : Mstar.select w00 = none := by
    cases hs : Mstar.select w00 with
    | none => rfl
    | some e =>
      exfalso
      have he_mem : e ∈ Mstar.offers := by
        have hm := (Mstar.isChoice w00).1
        rwa [hs] at hm
      have hp_pos : 0 < e.price := hMs_pos e he_mem
      have hc := Mstar.isChoice w00
      rw [hs] at hc
      have hp_le := price_le_bundleValue_of_isChoice hc
      have hbw00 : bundleValue w00 = 0 := by simp [bundleValue, w00, Fin.sum_univ_two]
      rw [hbw00] at hp_le
      exact (not_lt_of_ge hp_le) hp_pos
  have hMs_no_free : freeGood0 ∉ Mstar.offers := by
    intro hm
    have hp := hMs_pos freeGood0 hm
    norm_num [freeGood0] at hp
  have hMs_rev : Mstar.revenue μ = ENNReal.ofReal (1 / 2) :=
    (le_antisymm (hM_opt Mstar) (hMs_great.2 ⟨M, rfl⟩)).trans hM_rev
  have hMs_ne_M' : Mstar.offers ≠ M'.offers := by
    intro heq
    exact hMs_no_free (heq.symm ▸ hM'_off.symm ▸ hmem_chosen)
  exact ⟨hne, hprob, hpos_atom, Mstar, M, M', hMs_card, hMs_pos, hMs_sel00, hMs_no_free,
    hMs_rev, hMs_ne_M', hM_opt, hne_sets, hnot_all_pos, hM'_off, hM'_card, hM'_out,
    hM'_util, hM'_rev_eq.trans hM_rev, hM'_opt⟩

/-! ### 4. Simultaneous `Menu` and `MeasurableSellingMechanism` attainment on `twoAxisLaw H` -/

example (H : ℝ≥0) (hH : 1 ≤ H) :
    ∃ Mstar : Menu (Fin 2),
      Mstar.offers.card ≤ 2 ∧
      (∀ e ∈ Mstar.offers, 0 < e.price) ∧
      Mstar.revenue (twoAxisLaw H) = ↑(2 * H / (H + 1) : ℝ≥0) ∧
      IsGreatest (range fun M : Menu (Fin 2) => M.revenue (twoAxisLaw H))
        (Mstar.revenue (twoAxisLaw H)) ∧
      IsGreatest (range fun N : MeasurableSellingMechanism (additiveValue (ι := Fin 2)) =>
        N.positiveRevenue (twoAxisLaw H))
        (Mstar.toMeasurableSellingMechanism.positiveRevenue (twoAxisLaw H)) ∧
      IsGreatest (range fun N : MeasurableSellingMechanism (additiveValue (ι := Fin 2)) =>
        N.expectedRevenue (twoAxisLaw H))
        (Mstar.toMeasurableSellingMechanism.expectedRevenue (twoAxisLaw H)) ∧
      ∀ m, 2 ≤ m → menuRevenue (twoAxisLaw H) m = ↑(2 * H / (H + 1) : ℝ≥0) := by
  classical
  let S : Finset (Valuation (Fin 2)) := {axisValue 0 1, axisValue 1 H}
  have hS_card : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have := twoAxisLaw_isProbabilityMeasure H
  have hae : ∀ᵐ v ∂twoAxisLaw H, v ∈ S := by
    rw [ae_iff]
    change twoAxisLaw H (S : Set (Valuation (Fin 2)))ᶜ = 0
    unfold twoAxisLaw
    have hm1 : axisValue 0 1 ∈ (S : Set (Valuation (Fin 2))) := Finset.mem_insert_self _ _
    have hm2 : axisValue 1 H ∈ (S : Set (Valuation (Fin 2))) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp [hm1, hm2]
  obtain ⟨Mstar, hcard, hpos, hgreat_menu, hmenuRev, hgreat_pos, hgreat_exp⟩ :=
    exists_optimal_menu_of_ae_mem (twoAxisLaw H) S hae
  have hrev2 : Mstar.revenue (twoAxisLaw H) = ↑(2 * H / (H + 1) : ℝ≥0) :=
    (hmenuRev 2 hS_card).symm.trans (menuRevenue_twoAxisLaw H hH)
  exact ⟨Mstar, hcard.trans hS_card, hpos, hrev2, hgreat_menu, hgreat_pos, hgreat_exp,
    fun m hm => (hmenuRev m (hS_card.trans hm)).trans hrev2⟩

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSupportMenuOptimum
