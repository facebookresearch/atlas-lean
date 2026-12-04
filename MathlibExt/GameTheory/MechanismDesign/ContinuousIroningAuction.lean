/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
public import MathlibExt.GameTheory.MechanismDesign.ContinuousIroning
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Myerson's optimal auction for irregular densities

Bidders have independent values; bidder `i`'s value has a continuous positive normalized
density `f i` on `[0, h i]`, and `bar i` is an ironed virtual value of it
(`IsIronedVirtualValue`). No regularity is assumed.

* For every feasible Bayesian incentive-compatible mechanism, each bidder's expected virtual
  surplus `E[φᵢ(tᵢ) pᵢ(t)]` is at most its expected ironed virtual surplus
  `E[barᵢ(tᵢ) pᵢ(t)]` (`integral_virtualValue_mul_le_ironed`).
* The *ironed auction* is the score auction of `SingleItemOptimalAuction` with the scores
  `barᵢ` of the clamped reports: the highest positive ironed virtual value wins, ties go to the
  lowest index, and the winner pays Myerson's payment. Its allocation depends on a report only
  through its ironed value, so it is constant where the ironed value is, and its expected
  revenue equals its expected ironed virtual surplus (`integral_sum_ironedPay_eq`).
* It earns at least as much as every feasible Bayesian incentive-compatible, interim
  individually rational mechanism with integrable payments
  (`integral_sum_pay_le_ironedPay`; Myerson 1981, §6).

The ironed virtual values are given, not constructed.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §6, with
  zero revision effects and seller value `0`: (6.1)–(6.5) define the ironed value assumed here
  (`IsIronedVirtualValue`), and `integral_sum_pay_le_ironedPay` is the Theorem of §6 (p. 69),
  proved as there by the integration by parts (6.9), pointwise maximization (6.11), the ironing
  inequality (6.12) and the pooling equality (6.13). Myerson splits ties uniformly; the score
  auction here breaks them toward the lowest index.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-- **Ironed score** of bidder `i` at report `z`: its ironed virtual value at the report
clamped to the support. -/
noncomputable def ironedScore {n : ℕ} (h : Fin n → ℝ) (bar : Fin n → ℝ → ℝ) (i : Fin n)
    (z : ℝ) : ℝ :=
  bar i (clampValue (h i) z)

section Ironed

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}
  {hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1} {bar : Fin n → ℝ → ℝ}

/-- Ironed scores are nondecreasing in the report. -/
theorem monotone_ironedScore (hbar : ∀ i, IsIronedVirtualValue (f i) (h i) (hf1 i) (bar i))
    (i : Fin n) : Monotone (ironedScore h bar i) := fun _ _ hxy ↦
  (hbar i).monotoneOn (clampValue_mem (hbar i).support_pos.le _)
    (clampValue_mem (hbar i).support_pos.le _) (monotone_clampValue _ hxy)

/-- Ironed scores are measurable. -/
theorem measurable_ironedScore (hbar : ∀ i, IsIronedVirtualValue (f i) (h i) (hf1 i) (bar i))
    (i : Fin n) : Measurable (ironedScore h bar i) :=
  (monotone_ironedScore hbar i).measurable

/-- On the support, the ironed score is the ironed value. -/
theorem ironedScore_of_mem (i : Fin n) {z : ℝ} (hz : z ∈ Icc 0 (h i)) :
    ironedScore h bar i z = bar i z := by
  unfold ironedScore; rw [clampValue_of_mem hz]

/-- Ironed scores are bounded by the ironed values at the ends of the support. -/
theorem abs_ironedScore_le (hbar : ∀ i, IsIronedVirtualValue (f i) (h i) (hf1 i) (bar i))
    (i : Fin n) (z : ℝ) : |ironedScore h bar i z| ≤ max |bar i 0| |bar i (h i)| := by
  have hh := (hbar i).support_pos.le
  have hz := clampValue_mem hh z
  have h1 := (hbar i).monotoneOn ⟨le_rfl, hh⟩ hz hz.1
  have h2 := (hbar i).monotoneOn hz ⟨hh, le_rfl⟩ hz.2
  unfold ironedScore
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h1),
    h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-! ### Marginalization

The marginalization lemmas of `VirtualWelfare` are private to that module; these are their
analogues for the value laws on `[0, h i]`. -/

private theorem measurePreserving_update_pi'
    (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => update p.1 i p.2)
      ((Measure.pi ν).prod (ν i)) (Measure.pi ν) := by
  have hMeas : Measurable (fun p : (Fin n → ℝ) × ℝ => update p.1 i p.2) := measurable_update'
  refine ⟨hMeas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hMeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin n → ℝ) × ℝ => update p.1 i p.2) ⁻¹' (pi univ s)
      = pi univ (update s i univ) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_prod, mem_pi, mem_univ]
    constructor
    · intro hp
      refine ⟨fun j _ => ?_, by simpa [update] using hp i trivial⟩
      by_cases hj : j = i
      · simp [update, hj]
      · simpa [update, hj] using hp j trivial
    · rintro ⟨h1, h2⟩ j _
      by_cases hj : j = i
      · rw [hj]
        simpa [update] using h2
      · simpa [update, hj] using h1 j trivial
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : (∏ j, ν j (update s i univ j)) = ∏ j ∈ Finset.univ.erase i, ν j (s j) := by
    rw [← Finset.prod_erase_mul _ _ (a := i) (Finset.mem_univ i)]
    rw [show update s i univ i = univ by simp [update], measure_univ, mul_one]
    exact Finset.prod_congr rfl fun j hj => by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

private theorem integral_eq_integral_integral_update'
    (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin n)
    {g : (Fin n → ℝ) → ℝ} (hg : Integrable g (Measure.pi ν)) :
    ∫ t, g t ∂(Measure.pi ν) = ∫ s, (∫ t, g (update t i s) ∂(Measure.pi ν)) ∂(ν i) := by
  have hmp := measurePreserving_update_pi' ν i
  have hF : Integrable (fun p : (Fin n → ℝ) × ℝ => g (update p.1 i p.2))
      ((Measure.pi ν).prod (ν i)) := hmp.integrable_comp_of_integrable hg
  have hfm : AEStronglyMeasurable g
      (((Measure.pi ν).prod (ν i)).map (fun p : (Fin n → ℝ) × ℝ => update p.1 i p.2)) := by
    rw [hmp.map_eq]
    exact hg.aestronglyMeasurable
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hfm]
  exact integral_prod_symm _ hF

private theorem integral_valueLaw_eq_interval' (i : Fin n) (hh : 0 < h i)
    (hfc : ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (g : ℝ → ℝ) :
    ∫ s, g s ∂(valueLaw f (fun _ => 0) h i) = ∫ s in (0 : ℝ)..h i, g s * f i s := by
  have hAE : AEMeasurable (fun t => ENNReal.ofReal (f i t)) (volume.restrict (Icc 0 (h i))) :=
    (hfc.aemeasurable measurableSet_Icc).ennreal_ofReal
  unfold valueLaw
  rw [integral_withDensity_eq_integral_toReal_smul₀ hAE
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (h i))),
      (ENNReal.ofReal (f i s)).toReal • g s = g s * f i s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [ENNReal.toReal_ofReal (hfpos s hs).le, smul_eq_mul, mul_comm]
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]

/-- **Marginal form of an own-value-weighted allocation.** Under the product of the value laws,
`E[g(tᵢ) pᵢ(t)] = ∫₀^{hᵢ} g Qᵢ fᵢ`, where `Qᵢ` is bidder `i`'s interim allocation. -/
theorem integral_mul_eq_interval (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1' : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) {p : (Fin n → ℝ) → Fin n → ℝ} (i : Fin n)
    {g : ℝ → ℝ} (hg : Integrable (fun t => g (t i) * p t i)
      (Measure.pi (valueLaw f (fun _ => 0) h))) :
    ∫ t, g (t i) * p t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) =
      ∫ s in (0 : ℝ)..h i, g s * interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) p i s *
        f i s := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1' j)
  rw [integral_eq_integral_integral_update' (valueLaw f (fun _ => 0) h) i hg]
  have hinner : ∀ s : ℝ, (∫ t, g (update t i s i) * p (update t i s) i
      ∂(Measure.pi (valueLaw f (fun _ => 0) h))) =
      g s * interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) p i s := by
    intro s
    simp only [update_self]
    exact integral_const_mul _ _
  simp only [hinner]
  rw [integral_valueLaw_eq_interval' i (hh i) (hfc i) (hfpos i)]

variable (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
  (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)

include hh hfc hfpos in
/-- The virtual value weighted by a measurable `[0, 1]`-valued allocation is integrable. -/
theorem integrable_virtualValue_mul {p : (Fin n → ℝ) → Fin n → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    Integrable (fun t => virtualValue (f i) 0 (h i) (hf1 i) (t i) * p t i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  obtain ⟨C, hC⟩ := exists_abs_score_le (hf1 := hf1) hh hfc hfpos i
  have hint : Integrable (fun t => score f h hf1 i (t i) * p t i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) := by
    refine Integrable.of_bound (((continuous_score hh hfc hfpos i).measurable.comp
      (measurable_pi_apply i)).mul (hpm i)).aestronglyMeasurable C (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h3 : |p t i| ≤ 1 := abs_le.2 ⟨by linarith [(hp t i).1], (hp t i).2⟩
    calc |score f h hf1 i (t i)| * |p t i| ≤ C * 1 :=
          mul_le_mul (hC (t i)) h3 (abs_nonneg _) ((abs_nonneg _).trans (hC (t i)))
      _ = C := mul_one C
  refine hint.congr ?_
  filter_upwards [ae_mem_Icc hh hfc hfpos hf1 i] with t ht
  rw [score_of_mem i ht]

include hh hfc hfpos in
/-- The ironed virtual value weighted by a measurable `[0, 1]`-valued allocation is
integrable. -/
theorem integrable_ironed_mul (hbar : ∀ i, IsIronedVirtualValue (f i) (h i) (hf1 i) (bar i))
    {p : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    Integrable (fun t => bar i (t i) * p t i) (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  have hint : Integrable (fun t => ironedScore h bar i (t i) * p t i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) := by
    refine Integrable.of_bound (((measurable_ironedScore hbar i).comp
      (measurable_pi_apply i)).mul (hpm i)).aestronglyMeasurable
      (max |bar i 0| |bar i (h i)|) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h3 : |p t i| ≤ 1 := abs_le.2 ⟨by linarith [(hp t i).1], (hp t i).2⟩
    calc |ironedScore h bar i (t i)| * |p t i| ≤ max |bar i 0| |bar i (h i)| * 1 :=
          mul_le_mul (abs_ironedScore_le hbar i _) h3 (abs_nonneg _)
            ((abs_nonneg _).trans (abs_ironedScore_le hbar i (t i)))
      _ = _ := mul_one _
  refine hint.congr ?_
  filter_upwards [ae_mem_Icc hh hfc hfpos hf1 i] with t ht
  rw [ironedScore_of_mem i ht]

include hh hfc hfpos in
/-- **Ironing inequality for several bidders.** For a measurable `[0, 1]`-valued allocation
whose interim allocation is incentive compatible (hence nondecreasing) on `[0, h i]`, bidder
`i`'s expected virtual surplus is at most its expected ironed virtual surplus. -/
theorem integral_virtualValue_mul_le_ironed
    (hbar : ∀ i, IsIronedVirtualValue (f i) (h i) (hf1 i) (bar i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (i : Fin n)
    (hIC : IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) p i)
      (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) x i) 0 (h i)) :
    ∫ t, virtualValue (f i) 0 (h i) (hf1 i) (t i) * p t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∫ t, bar i (t i) * p t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
  rw [integral_mul_eq_interval hh hfc hfpos hf1 i
      (integrable_virtualValue_mul hh hfc hfpos hpm hp i),
    integral_mul_eq_interval hh hfc hfpos hf1 i (integrable_ironed_mul hh hfc hfpos hbar hpm hp i)]
  exact (hbar i).integral_virtualValue_mul_le hIC.allocation_monotoneOn

/-! ### The ironed auction -/

include hh hfc hfpos in
/-- **Revenue of the ironed auction.** It equals the expected ironed virtual surplus of its
allocation. -/
theorem integral_sum_ironedPay_eq (hbar : ∀ i, IsIronedVirtualValue (f i) (h i) (hf1 i) (bar i)) :
    ∫ t, ∑ i, scorePay (ironedScore h bar) t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) =
      ∫ t, ∑ i, bar i (t i) * scoreAlloc (ironedScore h bar) t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have hσ := measurable_ironedScore hbar
  have hσm := monotone_ironedScore hbar
  have hpm := measurable_scoreAlloc hσ
  have hp : ∀ t i, scoreAlloc (ironedScore h bar) t i ∈ Icc (0 : ℝ) 1 := scoreAlloc_mem_Icc
  rw [integral_sum_scorePay_eq hσ hσm hh hfc hfpos hf1,
    integral_finsetSum _ fun i _ => integrable_virtualValue_mul hh hfc hfpos hpm hp i,
    integral_finsetSum _ fun i _ => integrable_ironed_mul hh hfc hfpos hbar hpm hp i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_eq_interval hh hfc hfpos hf1 i
      (integrable_virtualValue_mul hh hfc hfpos hpm hp i),
    integral_mul_eq_interval hh hfc hfpos hf1 i (integrable_ironed_mul hh hfc hfpos hbar hpm hp i)]
  refine (hbar i).integral_virtualValue_mul_eq
    (score_bic hσ hσm hh hfc hfpos hf1 i).allocation_monotoneOn ?_
  intro v hv hgap
  obtain ⟨ε, hε, hloc⟩ := (hbar i).locally_constant v hv hgap
  refine ⟨ε, hε, fun t ht htv => ?_⟩
  unfold interimAlloc
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only
  rw [scoreAlloc_congr (σ := ironedScore h bar) (t := update τ i t) (t' := update τ i v)
    fun j => ?_]
  by_cases hj : j = i
  · subst hj
    simp only [update_self, ironedScore_of_mem j ht, ironedScore_of_mem j hv, hloc t ht htv]
  · simp only [update_of_ne hj]

include hh hfc hfpos in
/-- **Admissibility of the ironed auction.** The ironed score auction belongs to the benchmark
class: it is feasible, Bayesian incentive compatible and interim individually rational, with
integrable payments. -/
theorem isFeasibleBICIR_ironedAuction
    (hbar : ∀ i, IsIronedVirtualValue (f i) (h i) (hf1 i) (bar i)) :
    IsFeasibleBICIR f h (scoreAlloc (ironedScore h bar)) (scorePay (ironedScore h bar)) :=
  isFeasibleBICIR_scoreAuction (measurable_ironedScore hbar) (monotone_ironedScore hbar) hh hfc
    hfpos hf1

include hh hfc hfpos in
/-- **Optimality of the ironed auction** (Myerson 1981, §6). For independent values with
continuous positive densities and ironed virtual values `bar`, the ironed auction earns at least
as much expected revenue as every feasible Bayesian incentive-compatible, interim individually
rational mechanism with integrable payments under the same product law. -/
theorem integral_sum_pay_le_ironedPay
    (hbar : ∀ i, IsIronedVirtualValue (f i) (h i) (hf1 i) (bar i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hadm : IsFeasibleBICIR f h p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∫ t, ∑ i, scorePay (ironedScore h bar) t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have hσ := measurable_ironedScore hbar
  have hp01 : ∀ t i, p t i ∈ Icc (0 : ℝ) 1 :=
    fun t i => mem_Icc_of_mem_feasibleSet (hadm.alloc_mem t) i
  have hq01 : ∀ t i, scoreAlloc (ironedScore h bar) t i ∈ Icc (0 : ℝ) 1 := scoreAlloc_mem_Icc
  rw [integral_sum_payment_eq f (fun _ => 0) h hh hfc hfpos hf1 hadm.measurable_alloc hp01
    hadm.integrable_pay hadm.integrable_pay_update hadm.bic,
    integral_sum_ironedPay_eq hh hfc hfpos hbar,
    integral_finsetSum _ fun i _ =>
      integrable_virtualValue_mul hh hfc hfpos hadm.measurable_alloc hp01 i]
  have hU : 0 ≤ ∑ i, truthfulUtility
      (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) p i)
      (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) x i) 0 :=
    Finset.sum_nonneg fun i _ => hadm.interimIR i 0 ⟨le_rfl, (hh i).le⟩
  have hvir : ∑ i, ∫ t, virtualValue (f i) 0 (h i) (hf1 i) (t i) * p t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∑ i, ∫ t, bar i (t i) * p t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) :=
    Finset.sum_le_sum fun i _ => integral_virtualValue_mul_le_ironed hh hfc hfpos hbar
      hadm.measurable_alloc hp01 i (hadm.bic i)
  have hpt : ∑ i, ∫ t, bar i (t i) * p t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∫ t, ∑ i, bar i (t i) * scoreAlloc (ironedScore h bar) t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
    rw [← integral_finsetSum _ fun i _ =>
      integrable_ironed_mul hh hfc hfpos hbar hadm.measurable_alloc hp01 i]
    refine integral_mono_ae
      (integrable_finsetSum _ fun i _ =>
        integrable_ironed_mul hh hfc hfpos hbar hadm.measurable_alloc hp01 i)
      (integrable_finsetSum _ fun i _ =>
        integrable_ironed_mul hh hfc hfpos hbar (measurable_scoreAlloc hσ) hq01 i) ?_
    have hall : ∀ᵐ t ∂(Measure.pi (valueLaw f (fun _ => 0) h)), ∀ i, t i ∈ Icc 0 (h i) :=
      ae_all_iff.mpr fun i => ae_mem_Icc hh hfc hfpos hf1 i
    filter_upwards [hall] with t ht
    have e : ∀ q : Fin n → ℝ, ∑ i, bar i (t i) * q i =
        ∑ j, (fun j => ironedScore h bar j (t j)) j * q j := fun q =>
      Finset.sum_congr rfl fun j _ => by dsimp only; rw [ironedScore_of_mem j (ht j)]
    rw [e, e]
    exact sum_mul_le_sum_mul_scoreWinAlloc _ _ (hadm.alloc_mem t)
  linarith

end Ironed

end MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
