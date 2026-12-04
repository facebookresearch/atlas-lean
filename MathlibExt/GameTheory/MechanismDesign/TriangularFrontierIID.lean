/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TriangularFrontierSubset
public import MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Compact i.i.d. regular density subcase: exact `OPT = AR` (ratio `1`)

For `n ≥ 1` independent identically distributed buyers with a continuous positive normalized
density `g` on `[0, H]` (`H > 0`) and nondecreasing virtual value, this file proves that the
support-admissible optimum `optimalSupportRevenue` of `TriangularFrontierSubset` coincides with
Myerson's optimal auction revenue (`SingleItemOptimalAuction`) and with the canonical
anonymous-reserve benchmark (`SingleItemPricing.anonymousReserveBenchmark`):

* `optimalSupportRevenue_iidLaw_eq`:
  `optimalSupportRevenue (iidLaw n g H) = iidOptimalRevenue n g H hg1`, proved by lifting any
  carrier-restricted mechanism via `ExAnteRelaxation.SupportEnvelope` to a global IC/IR interim
  menu on `[0, H]` and applying Myerson's virtual-surplus identity.
* `anonymousReserveBenchmark_eq_ofReal_iidOptimal`: `AR = ENNReal.ofReal OPT`, via
  `SingleItemReserveAuction.exists_reserve` and `integral_sum_reservePay_eq_optimal` (where the
  strict-reserve rule of `SingleItemReserveAuction` and the inclusive-reserve receipt of
  `SingleItemPricing.reserveReceipt` agree off the measure-zero hyperplanes `t i = r`).
* `iid_regular_density_optimalSupportRevenue_div_ar_eq_one`: `OPT / AR = 1` directly for
  `optimalSupportRevenue` and `anonymousReserveBenchmark`.

Scope: this theorem applies to the compact-support continuous positive density subclass, not to
arbitrary regular i.i.d. laws (which may have atoms or unbounded support and need not admit an
attained reserve).
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.TriangularFrontier

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

variable {n : ℕ} [Nonempty (Fin n)] {g : ℝ → ℝ} {H : ℝ}

/-- The product of `n` i.i.d. copies of the density law `g` on `[0, H]`. -/
noncomputable abbrev iidLaw (n : ℕ) (g : ℝ → ℝ) (H : ℝ) : Fin n → Measure ℝ :=
  valueLaw (fun _ : Fin n => g) (fun _ => 0) (fun _ => H)

/-- Myerson optimal expected revenue for `n` i.i.d. regular buyers with density `g` on `[0, H]`. -/
noncomputable def iidOptimalRevenue (n : ℕ) (g : ℝ → ℝ) (H : ℝ)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1) : ℝ :=
  ∫ t, ∑ i, optimalPay (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) t i
    ∂Measure.pi (iidLaw n g H)

omit [Nonempty (Fin n)] in
private theorem ae_forall_ne_reserve (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t) (hg1 : ∫ t in (0 : ℝ)..H, g t = 1) (r : ℝ) :
    ∀ᵐ t ∂Measure.pi (iidLaw n g H), ∀ i : Fin n, t i ≠ r := by
  have : ∀ i, IsProbabilityMeasure (iidLaw n g H i) := fun _ =>
    isProbabilityMeasure_valueLaw hH hgc hgpos hg1
  rw [ae_all_iff]
  intro i
  have h0 : iidLaw n g H i {r} = 0 := by
    unfold iidLaw valueLaw
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (measurableSet_singleton r)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  have hmp := measurePreserving_eval (iidLaw n g H) i
  have hne : ∀ᵐ x ∂(iidLaw n g H i), x ≠ r := by
    rw [ae_iff]; simpa using h0
  rw [← hmp.map_eq] at hne
  exact (ae_map_iff hmp.measurable.aemeasurable (measurableSet_singleton r).compl).mp hne

omit [Nonempty (Fin n)] in
private theorem ae_forall_mem_Icc_iid (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t) (hg1 : ∫ t in (0 : ℝ)..H, g t = 1) :
    ∀ᵐ t ∂Measure.pi (iidLaw n g H), ∀ i : Fin n, t i ∈ Icc 0 H := by
  have : ∀ i, IsProbabilityMeasure (iidLaw n g H i) := fun _ =>
    isProbabilityMeasure_valueLaw hH hgc hgpos hg1
  rw [ae_all_iff]
  intro i
  have h0 : iidLaw n g H i (Icc 0 H)ᶜ = 0 := by
    unfold iidLaw valueLaw
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hmp := measurePreserving_eval (iidLaw n g H) i
  have hmem : ∀ᵐ x ∂(iidLaw n g H i), x ∈ Icc 0 H := ae_iff.2 h0
  rw [← hmp.map_eq] at hmem
  exact (ae_map_iff hmp.measurable.aemeasurable measurableSet_Icc).mp hmem

/-! ### Exact equivalence between `optimalSupportRevenue` and `iidOptimalRevenue` -/

omit [Nonempty (Fin n)] in
/-- Any `IsFeasibleBICIR` mechanism on `[0, H]` is `IsSupportAdmissible` on `S i = Icc 0 H`. -/
theorem isSupportAdmissible_of_isFeasibleBICIR
    {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsFeasibleBICIR (fun _ : Fin n => g) (fun _ => H) p x) :
    IsSupportAdmissible (iidLaw n g H) (fun _ => Icc 0 H) p x := by
  refine ⟨fun _ => ?_, hadm.measurable_alloc,
    fun t i => (hadm.alloc_mem t).1 i,
    fun t => (hadm.alloc_mem t).2, hadm.integrable_pay, hadm.integrable_pay_update,
    hadm.bic, hadm.interimIR⟩
  unfold iidLaw valueLaw
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

omit [Nonempty (Fin n)] in
/-- **Upper bound over arbitrary carriers:** any support-admissible mechanism under `iidLaw n g H`
earns at most `iidOptimalRevenue n g H hg1`, via `SupportEnvelope` + Myerson's identity. -/
theorem integral_sum_pay_le_iidOptimal_of_supportAdmissible (hH : 0 < H)
    (hgc : ContinuousOn g (Icc 0 H)) (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H))
    {S : Fin n → Set ℝ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsSupportAdmissible (iidLaw n g H) S p x) :
    ∫ t, ∑ i, x t i ∂Measure.pi (iidLaw n g H) ≤ iidOptimalRevenue n g H hg1 := by
  have hS := hadm.carrier
  have hpm := hadm.measurable_alloc
  have hp := hadm.alloc_mem_Icc
  have hfeas := hadm.alloc_sum_le_one
  have hx := hadm.integrable_pay
  have hIC := hadm.bic_support
  have hIR := hadm.ir_support
  have : ∀ i, IsProbabilityMeasure (iidLaw n g H i) := fun _ =>
    isProbabilityMeasure_valueLaw hH hgc hgpos hg1
  set μ := Measure.pi (iidLaw n g H) with hμ
  have hφ_int : ∀ i, Integrable (fun t => virtualValue g 0 H hg1 (t i) * p t i) μ := by
    intro i
    have hφc : ContinuousOn (virtualValue g 0 H hg1) (Icc 0 H) :=
      (continuous_score (f := fun _ : Fin 1 => g) (h := fun _ => H) (hf1 := fun _ => hg1)
        (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) 0).continuousOn.congr
        fun t ht => (score_of_mem (f := fun _ : Fin 1 => g) (h := fun _ => H)
          (hf1 := fun _ => hg1) 0 ht).symm
    obtain ⟨c, _, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hH.le) hφc.norm
    have hφae : AEStronglyMeasurable (virtualValue g 0 H hg1) (iidLaw n g H i) :=
      AEStronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous (volume.restrict (Icc 0 H))
          (fun t => ENNReal.ofReal (g t)))
        ((hφc.aemeasurable measurableSet_Icc).aestronglyMeasurable)
    have hpi : Integrable (fun t => p t i) μ :=
      Integrable.of_bound (hpm i).aestronglyMeasurable 1 (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hp t i).1, (hp t i).2])
    refine Integrable.bdd_mul hpi
      (hφae.comp_measurePreserving (measurePreserving_eval (iidLaw n g H) i))
      (c := ‖virtualValue g 0 H hg1 c‖) ?_
    filter_upwards [ae_forall_mem_Icc_iid (n := n) hH hgc hgpos hg1] with t ht
    exact hcmax (ht i)
  have hper : ∀ i : Fin n, ∫ t, x t i ∂μ ≤ ∫ t, virtualValue g 0 H hg1 (t i) * p t i ∂μ := by
    intro i
    set Q := interimAlloc μ p i
    set P := interimPayment μ x i
    have hQ01 : ∀ s ∈ S i, Q s ∈ Icc (0 : ℝ) 1 := fun s _ =>
      interimAlloc_mem_Icc (iidLaw n g H) hpm hp i s
    set Qt := envelopeAlloc (S i) Q P
    set Pt := envelopePay (S i) Q P
    have hae : ∀ᵐ s ∂(iidLaw n g H i), s ∈ S i := ae_iff.2 (hS i)
    have hPe : Pt =ᵐ[iidLaw n g H i] P := hae.mono fun s hs =>
      envelopePay_of_mem (hIC i) hQ01 (hIR i) hs
    have hQe : Qt =ᵐ[iidLaw n g H i] Q := hae.mono fun s hs => envelopeAlloc_of_mem hs
    have hpay : ∫ t, x t i ∂μ = ∫ s in (0 : ℝ)..H, Pt s * g s := by
      rw [integral_eq_integral_integral_update' (iidLaw n g H) i (hx i)]
      change (∫ s, P s ∂iidLaw n g H i) = _
      rw [← integral_congr_ae hPe,
        integral_valueLaw_eq_intervalIntegral (fun _ : Fin n => g) (fun _ => 0) (fun _ => H)
          i hH hgpos hgc Pt]
    have hICt : IsIncentiveCompatibleOn Qt Pt 0 H :=
      isIncentiveCompatibleOn_envelope (hIC i) hQ01 (hIR i) 0 H
    have hUt : 0 ≤ truthfulUtility Qt Pt 0 := by
      rw [truthfulUtility_envelope]
      exact menuUtility_nonneg (hIC i) hQ01 0
    have hmyerson := integral_payment_mul_density hH hgc hgpos hg1 hICt
    have hvirt : ∫ s in (0 : ℝ)..H, virtualValue g 0 H hg1 s * Qt s * g s =
        ∫ t, virtualValue g 0 H hg1 (t i) * p t i ∂μ := by
      have hbridge := integral_valueLaw_eq_intervalIntegral (fun _ : Fin n => g) (fun _ => 0)
        (fun _ => H) i hH hgpos hgc (fun s => virtualValue g 0 H hg1 s * Qt s)
      rw [← hbridge]
      have hcong : (∫ s, virtualValue g 0 H hg1 s * Qt s ∂iidLaw n g H i) =
          ∫ s, virtualValue g 0 H hg1 s * Q s ∂iidLaw n g H i :=
        integral_congr_ae (hQe.mono fun s hs => by simp only [hs])
      rw [hcong]
      have hmarg := integral_eq_integral_integral_update' (iidLaw n g H) i (hφ_int i)
      rw [hmarg]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      have hred : (fun t => virtualValue g 0 H hg1 (Function.update t i s i) *
          p (Function.update t i s) i) =
          fun t => virtualValue g 0 H hg1 s * p (Function.update t i s) i := by
        funext t; rw [Function.update_self]
      change virtualValue g 0 H hg1 s * (∫ t, p (Function.update t i s) i ∂μ) = _
      dsimp only
      rw [hred, integral_const_mul]
    linarith
  have hsum : ∫ t, ∑ i, x t i ∂μ ≤ ∫ t, ∑ i, virtualValue g 0 H hg1 (t i) * p t i ∂μ := by
    rw [integral_finsetSum _ fun i _ => hx i, integral_finsetSum _ fun i _ => hφ_int i]
    exact Finset.sum_le_sum fun i _ => hper i
  have hopt_int : Integrable (fun t => ∑ i, virtualValue g 0 H hg1 (t i) *
      optimalAlloc (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) t i) μ := by
    have hadm_opt := isFeasibleBICIR_optimal (n := n) (f := fun _ => g) (h := fun _ => H)
      (hf1 := fun _ => hg1) (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hreg)
    refine integrable_finsetSum _ fun i _ => ?_
    have hφc : ContinuousOn (virtualValue g 0 H hg1) (Icc 0 H) :=
      (continuous_score (f := fun _ : Fin 1 => g) (h := fun _ => H) (hf1 := fun _ => hg1)
        (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) 0).continuousOn.congr
        fun t ht => (score_of_mem (f := fun _ : Fin 1 => g) (h := fun _ => H)
          (hf1 := fun _ => hg1) 0 ht).symm
    obtain ⟨c, _, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hH.le) hφc.norm
    have hφae : AEStronglyMeasurable (virtualValue g 0 H hg1) (iidLaw n g H i) :=
      AEStronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous (volume.restrict (Icc 0 H))
          (fun t => ENNReal.ofReal (g t)))
        ((hφc.aemeasurable measurableSet_Icc).aestronglyMeasurable)
    have hpi : Integrable (fun t => optimalAlloc (fun _ : Fin n => g) (fun _ => H)
        (fun _ => hg1) t i) μ :=
      Integrable.of_bound (hadm_opt.measurable_alloc i).aestronglyMeasurable 1
        (ae_of_all _ fun t => by
        have hmem := mem_Icc_of_mem_feasibleSet (hadm_opt.alloc_mem t) i
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hmem.1, hmem.2])
    refine Integrable.bdd_mul hpi
      (hφae.comp_measurePreserving (measurePreserving_eval (iidLaw n g H) i))
      (c := ‖virtualValue g 0 H hg1 c‖) ?_
    filter_upwards [ae_forall_mem_Icc_iid (n := n) hH hgc hgpos hg1] with t ht
    exact hcmax (ht i)
  have hvs_le : ∫ t, ∑ i, virtualValue g 0 H hg1 (t i) * p t i ∂μ ≤
      ∫ t, ∑ i, virtualValue g 0 H hg1 (t i) *
        optimalAlloc (fun _ : Fin n => g) (fun _ => H) (fun _ => hg1) t i ∂μ := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hφ_int i) hopt_int ?_
    filter_upwards [ae_sum_mul_le_optimalAlloc (n := n) (f := fun _ => g) (h := fun _ => H)
      (hf1 := fun _ => hg1) (fun _ => hH) (fun _ => hgc) (fun _ => hgpos)] with t ht
    exact ht (p t) ⟨fun i => (hp t i).1, hfeas t⟩
  have hopt_eq := integral_sum_optimalPay_eq (n := n) (f := fun _ => g) (h := fun _ => H)
    (hf1 := fun _ => hg1) (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hreg)
  unfold iidOptimalRevenue
  linarith

omit [Nonempty (Fin n)] in
/-- **Exact benchmark bridge:** on i.i.d. regular compact positive continuous densities,
`optimalSupportRevenue` equals Myerson's `iidOptimalRevenue`. -/
theorem optimalSupportRevenue_iidLaw_eq (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t) (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    optimalSupportRevenue (iidLaw n g H) = iidOptimalRevenue n g H hg1 := by
  have hmem : iidOptimalRevenue n g H hg1 ∈ optimalSupportRevenueSet (iidLaw n g H) :=
    ⟨fun _ => Icc 0 H, optimalAlloc (fun _ => g) (fun _ => H) (fun _ => hg1),
      optimalPay (fun _ => g) (fun _ => H) (fun _ => hg1),
      isSupportAdmissible_of_isFeasibleBICIR
        (isFeasibleBICIR_optimal (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hreg)),
      rfl⟩
  have hbdd : BddAbove (optimalSupportRevenueSet (iidLaw n g H)) := by
    refine ⟨iidOptimalRevenue n g H hg1, ?_⟩
    rintro R ⟨S, p, x, hadm, rfl⟩
    exact integral_sum_pay_le_iidOptimal_of_supportAdmissible hH hgc hgpos hg1 hreg hadm
  exact le_antisymm (csSup_le ⟨_, hmem⟩ fun R ⟨S, p, x, hadm, hR⟩ =>
      hR ▸ integral_sum_pay_le_iidOptimal_of_supportAdmissible hH hgc hgpos hg1 hreg hadm)
    (le_csSup hbdd hmem)

/-! ### Reserve tie-rule bridge (strict vs. inclusive cutoff) and `OPT / AR = 1` -/

/-- Off the reserve-tie hyperplanes `{t | ∃ i, t i = r}` and on nonnegative profiles, the total
payment of `SingleItemReserveAuction.reservePay r` equals `SingleItemPricing.reserveReceipt r`. -/
theorem sum_reservePay_eq_reserveReceipt_of_ne {r : ℝ} (hr : 0 ≤ r) {t : Fin n → ℝ}
    (ht0 : ∀ i, 0 ≤ t i) (hne : ∀ i, t i ≠ r) :
    ∑ i, SingleItemReserveAuction.reservePay r t i = SingleItemPricing.reserveReceipt r t := by
  have hpay : ∀ i, SingleItemReserveAuction.reservePay r t i =
      reservePrice r t i * SingleItemReserveAuction.reserveAlloc r t i :=
    fun i => reservePay_eq_reservePrice_mul hr t i (ht0 i)
  simp_rw [hpay]
  rw [reserveReceipt_eq]
  have hwin_iff : ∀ i, IsScoreWinner (fun j => reserveScore r j (t j)) i ↔
      r < t (vickreyWinner t) ∧ i = vickreyWinner t := by
    intro i
    unfold IsScoreWinner reserveScore
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hmax : ∀ j, t j ≤ t i := fun j => by linarith [h2 j]
      have hlt : ∀ j, j < i → t j < t i := fun j hj => by linarith [h3 j hj]
      have hwi : vickreyWinner t = i := by
        have hiS : i ∈ univ.filter (fun k => ∀ l, t l ≤ t k) :=
          mem_filter.2 ⟨mem_univ i, hmax⟩
        have hle : vickreyWinner t ≤ i := min'_le _ _ hiS
        rcases lt_or_eq_of_le hle with h | h
        · exact absurd (vickreyWinner_max t i) (not_le.2 (hlt _ h))
        · exact h
      exact ⟨by rw [hwi]; linarith, hwi.symm⟩
    · rintro ⟨h1, rfl⟩
      refine ⟨by linarith, fun j => by linarith [vickreyWinner_max t j], fun j hj => ?_⟩
      have hlt : t j < t (vickreyWinner t) := by
        by_contra hle
        push Not at hle
        have hjS : j ∈ univ.filter (fun k => ∀ l, t l ≤ t k) :=
          mem_filter.2 ⟨mem_univ j, fun l => (vickreyWinner_max t l).trans hle⟩
        exact absurd hj (not_lt.2 (min'_le _ _ hjS))
      linarith
  by_cases hgt : r < t (vickreyWinner t)
  · rw [ite_eq_left hgt.le]
    have hw : IsScoreWinner (fun j => reserveScore r j (t j)) (vickreyWinner t) :=
      (hwin_iff _).2 ⟨hgt, rfl⟩
    rw [Finset.sum_eq_single (vickreyWinner t)]
    · rw [SingleItemReserveAuction.reserveAlloc, scoreAlloc, scoreWinAlloc_of_isScoreWinner hw,
        mul_one]
      unfold reservePrice vickreyPrice
      split_ifs with hne_img
      · apply le_antisymm
        · refine (Finset.fold_max_le _).2 ⟨le_max_left _ _, fun j hj => ?_⟩
          exact (le_max' _ _ (mem_image.2 ⟨j, hj, rfl⟩)).trans (le_max_right _ _)
        · refine max_le ((Finset.le_fold_max _).2 (Or.inl le_rfl)) ?_
          refine max'_le _ _ _ fun y hy => ?_
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
          exact (Finset.le_fold_max _).2 (Or.inr ⟨j, hj, le_rfl⟩)
      · have hempty : univ.erase (vickreyWinner t) = ∅ := by
          by_contra hne_er
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne_er
          exact hne_img ⟨t j, mem_image.2 ⟨j, hj, rfl⟩⟩
        rw [hempty, fold_empty, max_eq_left hr]
    · intro j _ hjw
      have hnw : ¬ IsScoreWinner (fun k => reserveScore r k (t k)) j :=
        fun h => hjw ((hwin_iff j).1 h).2
      rw [SingleItemReserveAuction.reserveAlloc, scoreAlloc,
        scoreWinAlloc_of_not_isScoreWinner hnw, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hlt : ¬ r ≤ t (vickreyWinner t) := fun hle =>
      hgt (lt_of_le_of_ne hle (hne (vickreyWinner t)).symm)
    rw [ite_eq_right hlt]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnw : ¬ IsScoreWinner (fun k => reserveScore r k (t k)) j :=
      fun h => hgt ((hwin_iff j).1 h).1
    rw [SingleItemReserveAuction.reserveAlloc, scoreAlloc,
      scoreWinAlloc_of_not_isScoreWinner hnw, mul_zero]

/-- For an i.i.d. continuous positive density on `[0, H]`, `anonymousReserveRevenue` at any
`r ≥ 0` equals `ENNReal.ofReal` of `SingleItemReserveAuction.reservePay r`'s expected revenue. -/
theorem anonymousReserveRevenue_eq_ofReal_reservePay (hH : 0 < H)
    (hgc : ContinuousOn g (Icc 0 H)) (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1) {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue (iidLaw n g H) r =
      ENNReal.ofReal (∫ t, ∑ i, SingleItemReserveAuction.reservePay r t i
        ∂Measure.pi (iidLaw n g H)) := by
  have : ∀ i, IsProbabilityMeasure (iidLaw n g H i) := fun _ =>
    isProbabilityMeasure_valueLaw hH hgc hgpos hg1
  have hae : (fun t => SingleItemPricing.reserveReceipt r t) =ᵐ[Measure.pi (iidLaw n g H)]
      fun t => ∑ i, SingleItemReserveAuction.reservePay r t i := by
    filter_upwards [ae_forall_mem_Icc_iid (n := n) hH hgc hgpos hg1,
      ae_forall_ne_reserve (n := n) hH hgc hgpos hg1 r] with t ht hne
    exact (sum_reservePay_eq_reserveReceipt_of_ne hr (fun i => (ht i).1) hne).symm
  have hint : Integrable (fun t => ∑ i, SingleItemReserveAuction.reservePay r t i)
      (Measure.pi (iidLaw n g H)) :=
    integrable_finsetSum _ fun i _ =>
      integrable_scorePay (measurable_reserveScore r) (fun _ => hH) (fun _ => hgc)
        (fun _ => hgpos) (fun _ => hg1) i
  have hnn : 0 ≤ᵐ[Measure.pi (iidLaw n g H)]
      fun t => ∑ i, SingleItemReserveAuction.reservePay r t i := by
    filter_upwards [hae] with t ht
    rw [← ht]
    exact reserveReceipt_nonneg hr t
  unfold anonymousReserveRevenue
  rw [lintegral_congr_ae (hae.mono fun t ht => congrArg ENNReal.ofReal ht),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- For `n ≥ 1` i.i.d. regular buyers with continuous positive density `g` on `[0, H]`,
Myerson's optimal expected revenue is strictly positive. -/
theorem iidOptimalRevenue_pos (hH : 0 < H) (hgc : ContinuousOn g (Icc 0 H))
    (hgpos : ∀ t ∈ Icc 0 H, 0 < g t) (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    0 < iidOptimalRevenue n g H hg1 := by
  have : ∀ i, IsProbabilityMeasure (iidLaw n g H i) := fun _ =>
    isProbabilityMeasure_valueLaw hH hgc hgpos hg1
  obtain ⟨r, hr, hneg, hpos⟩ := exists_reserve (hg1 := hg1) hH hgc hgpos hreg
  have heq := integral_sum_reservePay_eq_optimal (n := n) (hg1 := hg1) hH hgc hgpos hreg hneg hpos
  have hAP_pos : 0 < ∫ t, anonymousReceipt r t ∂Measure.pi (iidLaw n g H) := by
    rw [expectedAnonymousRevenue_eq]
    have hlt1 : (iidLaw n g H (Classical.arbitrary (Fin n))).real (Iio r) < 1 := by
      rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
      have htail : 0 < (iidLaw n g H (Classical.arbitrary (Fin n))).real (Ici r) := by
        unfold iidLaw valueLaw
        rw [measureReal_def, withDensity_apply _ measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici]
        have hset : Ici r ∩ Icc 0 H = Icc r H := by
          ext x; simp only [mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hr.1.le.trans h1, h2⟩⟩
        rw [hset]
        have hgcr : ContinuousOn g (Icc r H) := hgc.mono (Icc_subset_Icc_left hr.1.le)
        have hnn : 0 ≤ᵐ[volume.restrict (Icc r H)] g :=
          ae_restrict_of_forall_mem measurableSet_Icc fun x hx =>
            (hgpos x ⟨hr.1.le.trans hx.1, hx.2⟩).le
        rw [← ofReal_integral_eq_lintegral_ofReal hgcr.integrableOn_Icc hnn,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2.le]
        exact intervalIntegral.intervalIntegral_pos_of_pos_on
          (hgcr.intervalIntegrable_of_Icc hr.2.le)
          (fun x hx => hgpos x ⟨hr.1.le.trans hx.1.le, hx.2.le⟩) hr.2
      linarith
    have hprod_lt : ∏ i, (iidLaw n g H i).real (Iio r) < 1 := by
      let i₀ := Classical.arbitrary (Fin n)
      rw [← Finset.mul_prod_erase univ _ (mem_univ i₀)]
      have hrest : ∏ j ∈ univ.erase i₀, (iidLaw n g H j).real (Iio r) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
      have hrest0 : 0 ≤ ∏ j ∈ univ.erase i₀, (iidLaw n g H j).real (Iio r) :=
        Finset.prod_nonneg fun _ _ => measureReal_nonneg
      have hi00 : 0 ≤ (iidLaw n g H i₀).real (Iio r) := measureReal_nonneg
      nlinarith
    exact mul_pos hr.1 (sub_pos.2 hprod_lt)
  have h1 : ENNReal.ofReal (∫ t, anonymousReceipt r t ∂Measure.pi (iidLaw n g H)) ≤
      ENNReal.ofReal (iidOptimalRevenue n g H hg1) := by
    rw [ofReal_integral_anonymousReceipt (iidLaw n g H) hr.1.le]
    have h2 : ENNReal.ofReal r * Measure.pi (iidLaw n g H) {b | r ≤ highestBid b} ≤
        anonymousReserveRevenue (iidLaw n g H) r := by
      rw [anonymousReserveRevenue_eq (iidLaw n g H) hr.1.le]
      exact le_self_add
    rw [anonymousReserveRevenue_eq_ofReal_reservePay hH hgc hgpos hg1 hr.1.le, heq] at h2
    exact h2
  have hpos' : (0 : ℝ≥0∞) < ENNReal.ofReal (iidOptimalRevenue n g H hg1) :=
    (ENNReal.ofReal_pos.2 hAP_pos).trans_le h1
  exact ENNReal.ofReal_pos.1 hpos'

/-- **Exact `AR = OPT`** for `n ≥ 1` i.i.d. regular compact continuous positive densities. -/
theorem anonymousReserveBenchmark_eq_ofReal_iidOptimal (hH : 0 < H)
    (hgc : ContinuousOn g (Icc 0 H)) (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    anonymousReserveBenchmark (iidLaw n g H) = ENNReal.ofReal (iidOptimalRevenue n g H hg1) := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [anonymousReserveRevenue_eq_ofReal_reservePay hH hgc hgpos hg1 (mem_Ici.1 hr)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact integral_sum_pay_le_optimal (fun _ => hH) (fun _ => hgc) (fun _ => hgpos)
      (fun _ => hreg)
      (isFeasibleBICIR_scoreAuction (measurable_reserveScore r) (monotone_reserveScore r)
        (fun _ => hH) (fun _ => hgc) (fun _ => hgpos) (fun _ => hg1))
  · obtain ⟨r, hr, hneg, hpos⟩ := exists_reserve (hg1 := hg1) hH hgc hgpos hreg
    have heq := integral_sum_reservePay_eq_optimal (n := n) (hg1 := hg1) hH hgc hgpos hreg
      hneg hpos
    unfold iidOptimalRevenue
    rw [← heq, ← anonymousReserveRevenue_eq_ofReal_reservePay hH hgc hgpos hg1 hr.1.le]
    exact le_iSup₂ (f := fun r (_ : r ∈ Ici (0 : ℝ)) => anonymousReserveRevenue (iidLaw n g H) r)
      r hr.1.le

/-- **Exact frontier ratio `OPT / AR = 1`** in terms of `optimalSupportRevenue` and
`anonymousReserveBenchmark`, for all `n ≥ 1` i.i.d. regular compact positive continuous
densities. -/
theorem iid_regular_density_optimalSupportRevenue_div_ar_eq_one (hH : 0 < H)
    (hgc : ContinuousOn g (Icc 0 H)) (hgpos : ∀ t ∈ Icc 0 H, 0 < g t)
    (hg1 : ∫ t in (0 : ℝ)..H, g t = 1)
    (hreg : MonotoneOn (virtualValue g 0 H hg1) (Icc 0 H)) :
    optimalSupportRevenue (iidLaw n g H) /
      (anonymousReserveBenchmark (iidLaw n g H)).toReal = 1 := by
  have hpos := iidOptimalRevenue_pos (n := n) hH hgc hgpos hg1 hreg
  rw [optimalSupportRevenue_iidLaw_eq hH hgc hgpos hg1 hreg,
    anonymousReserveBenchmark_eq_ofReal_iidOptimal hH hgc hgpos hg1 hreg,
    ENNReal.toReal_ofReal hpos.le, div_self hpos.ne']

end MathlibExt.GameTheory.MechanismDesign.TriangularFrontier
