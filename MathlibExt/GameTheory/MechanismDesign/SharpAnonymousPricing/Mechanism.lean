/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Statement
public import MathlibExt.GameTheory.MechanismDesign.PersonalizedSequentialPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue

@[expose] public section

/-! # Posted-price mechanisms are Bayes-optimal candidates

The lower half of JQ Theorem 1 is witnessed by mechanisms that are BIC and interim IR. This
file proves the generic step (assuming integrable fixed-report allocation and payment slices)
"ex-post IC and ex-post IR imply BIC and interim IR" and adapts the canonical identity-order
sequential posted-price mechanism (`SingleItemPricing.sequentialPostedPrice 1 pr`) to the
`SharpAnonymousPricing.Mechanism` record, establishing membership in the all-real-report
`IsBayesOptimalCandidate` class and transporting its expected-revenue formula from
`SingleItemPricing.sequentialPostedPriceRevenue`.

This is the transfer step "a revenue lower bound for a truthful posted-price mechanism is a
lower bound for the Bayes optimum". It does not prove any SPM/AP ratio bound. -/

open MeasureTheory Set Filter Topology Function

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {n : ℕ}

namespace Mechanism

variable (μ : Fin n → Measure ℝ) (M : Mechanism n)

/-- For true type `t` reporting `s`, interim utility equals the integral of the ex-post utility
when all fixed-report allocation and payment slices are integrable. -/
lemma interim_utility_eq (hx : ∀ i t, Integrable (fun v => M.alloc (update v i t) i) (Measure.pi μ))
    (hp : ∀ i t, Integrable (fun v => M.pay (update v i t) i) (Measure.pi μ)) (i : Fin n)
    (t s : ℝ) :
    t * M.interimAlloc μ i s - M.interimPay μ i s =
      ∫ v, (t * M.alloc (update v i s) i - M.pay (update v i s) i) ∂Measure.pi μ := by
  rw [integral_sub ((hx i s).const_mul t) (hp i s), integral_const_mul]
  rfl

/-- With integrable fixed-report allocation and payment slices, ex-post incentive compatibility
for every profile and real report implies BIC. -/
theorem isBIC_of_expost
    (hx : ∀ i t, Integrable (fun v => M.alloc (update v i t) i) (Measure.pi μ))
    (hp : ∀ i t, Integrable (fun v => M.pay (update v i t) i) (Measure.pi μ))
    (hic : ∀ i (v : Fin n → ℝ) t t',
      t * M.alloc (update v i t') i - M.pay (update v i t') i ≤
        t * M.alloc (update v i t) i - M.pay (update v i t) i) :
    M.IsBIC μ := by
  intro i
  refine Eventually.of_forall fun t t' => ?_
  rw [interim_utility_eq μ M hx hp, interim_utility_eq μ M hx hp]
  exact integral_mono (((hx i t').const_mul t).sub (hp i t')) (((hx i t).const_mul t).sub (hp i t))
    (fun v => hic i v t t')

/-- With integrable fixed-report allocation and payment slices, ex-post individual rationality
for every profile and real type implies interim IR. -/
theorem isInterimIR_of_expost
    (hx : ∀ i t, Integrable (fun v => M.alloc (update v i t) i) (Measure.pi μ))
    (hp : ∀ i t, Integrable (fun v => M.pay (update v i t) i) (Measure.pi μ))
    (hir : ∀ i (v : Fin n → ℝ) t, 0 ≤ t * M.alloc (update v i t) i - M.pay (update v i t) i) :
    M.IsInterimIR μ := by
  intro i
  refine Eventually.of_forall fun t => ?_
  rw [interim_utility_eq μ M hx hp]
  exact integral_nonneg (fun v => hir i v t)

end Mechanism

/-! ## Canonical identity-order sequential posted prices adapted to `Mechanism` -/

/-- Offer `pr 0, pr 1, …` in index order by adapting the canonical mechanism
`SingleItemPricing.sequentialPostedPrice 1 pr` to the `SharpAnonymousPricing.Mechanism` record. -/
noncomputable def spm (pr : Fin n → ℝ) : Mechanism n where
  alloc := (SingleItemPricing.sequentialPostedPrice 1 pr).alloc
  pay := (SingleItemPricing.sequentialPostedPrice 1 pr).pay

/-- Writes `(spm pr).alloc · i` as the indicator of `{b | IsFirstAcceptor 1 pr b i}`. -/
lemma spm_alloc_eq_indicator (pr : Fin n → ℝ) (i : Fin n) :
    (fun b => (spm pr).alloc b i) =
      {b | SingleItemPricing.IsFirstAcceptor 1 pr b i}.indicator (fun _ => (1 : ℝ)) := by
  classical
  funext b
  change (SingleItemPricing.sequentialPostedPrice 1 pr).alloc b i = _
  rw [SingleItemPricing.sequentialPostedPrice_alloc]
  by_cases h : SingleItemPricing.IsFirstAcceptor 1 pr b i <;> simp [h]

/-- The allocation function `b ↦ (spm pr).alloc b i` is measurable. -/
lemma measurable_spm_alloc (pr : Fin n → ℝ) (i : Fin n) :
    Measurable (fun b => (spm pr).alloc b i) := by
  rw [spm_alloc_eq_indicator]
  exact measurable_const.indicator (SingleItemPricing.measurableSet_setOf_isFirstAcceptor 1 pr i)

/-- Every allocation entry `(spm pr).alloc b i` lies in `[0, 1]`. -/
lemma spm_alloc_mem (pr b : Fin n → ℝ) (i : Fin n) :
    0 ≤ (spm pr).alloc b i ∧ (spm pr).alloc b i ≤ 1 := by
  have h := SingleItemPricing.sequentialPostedPrice_alloc_mem 1 pr b
  exact ⟨h.1 i, (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2⟩

/-- The sum of allocations of `spm pr` across buyers is at most `1`. -/
lemma spm_sum_alloc_le (pr b : Fin n → ℝ) : ∑ i, (spm pr).alloc b i ≤ 1 :=
  (SingleItemPricing.sequentialPostedPrice_alloc_mem 1 pr b).2

/-- Any bounded measurable function on a product probability space is integrable. -/
lemma integrable_of_bounded_measurable {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ v, |f v| ≤ C) :
    Integrable f (Measure.pi μ) :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun v => by
    simpa [Real.norm_eq_abs] using hC v)

variable (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

/-- The updated allocation slice `v ↦ (spm pr).alloc (update v i t) i` is integrable. -/
lemma spm_integrable_alloc_update (pr : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Integrable (fun v => (spm pr).alloc (update v i t) i) (Measure.pi μ) := by
  refine integrable_of_bounded_measurable ((measurable_spm_alloc pr i).comp
    (measurable_update' (a := i) |>.comp (measurable_id.prodMk measurable_const))) 1 (fun v => ?_)
  have := spm_alloc_mem pr (update v i t) i
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- The updated payment slice `v ↦ (spm pr).pay (update v i t) i` is integrable. -/
lemma spm_integrable_pay_update (pr : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Integrable (fun v => (spm pr).pay (update v i t) i) (Measure.pi μ) := by
  have heq : (fun v => (spm pr).pay (update v i t) i) =
      fun v => pr i * (spm pr).alloc (update v i t) i := by
    funext v; exact SingleItemPricing.sequentialPostedPrice_pay_eq_mul 1 pr (update v i t) i
  rw [heq]
  exact (spm_integrable_alloc_update μ pr i t).const_mul _

/-- The payment function `v ↦ (spm pr).pay v i` of `spm pr` is integrable. -/
lemma spm_integrable_pay (pr : Fin n → ℝ) (i : Fin n) :
    Integrable (fun v => (spm pr).pay v i) (Measure.pi μ) :=
  SingleItemPricing.integrable_sequentialPostedPrice_pay μ 1 pr i

/-- Fixed-order posted prices belong to the all-real-report `IsBayesOptimalCandidate` class under
any independent probability laws, proved directly from the canonical utility identity
`SingleItemPricing.sequentialPostedPrice_utility` and `isFirstAcceptor_update_self_iff` without
restricting types or reports to `ℝ≥0`. -/
theorem spm_isBayesOptimalCandidate (pr : Fin n → ℝ) :
    (spm pr).IsBayesOptimalCandidate μ := by
  refine ⟨⟨fun b i => (spm_alloc_mem pr b i).1, spm_sum_alloc_le pr,
    spm_integrable_alloc_update μ pr, spm_integrable_pay_update μ pr, spm_integrable_pay μ pr⟩,
    ?_, ?_⟩
  · refine Mechanism.isBIC_of_expost μ _ (spm_integrable_alloc_update μ pr)
      (spm_integrable_pay_update μ pr) fun i v t t' => ?_
    classical
    change (SingleItemPricing.sequentialPostedPrice 1 pr).utility i t (update v i t') ≤
      (SingleItemPricing.sequentialPostedPrice 1 pr).utility i t (update v i t)
    rw [SingleItemPricing.sequentialPostedPrice_utility,
      SingleItemPricing.sequentialPostedPrice_utility,
      if_congr (SingleItemPricing.isFirstAcceptor_update_self_iff 1 pr v i t') rfl rfl,
      if_congr (SingleItemPricing.isFirstAcceptor_update_self_iff 1 pr v i t) rfl rfl]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have : t < pr i := lt_of_not_ge fun ht => h2 ⟨ht, h1.2⟩
      linarith
    · linarith [h2.1]
    · exact le_rfl
  · refine Mechanism.isInterimIR_of_expost μ _ (spm_integrable_alloc_update μ pr)
      (spm_integrable_pay_update μ pr) fun i v t => ?_
    classical
    change 0 ≤ (SingleItemPricing.sequentialPostedPrice 1 pr).utility i t (update v i t)
    rw [SingleItemPricing.sequentialPostedPrice_utility]
    split_ifs with h
    · have h1 := h.1
      rw [update_self] at h1
      linarith
    · exact le_rfl

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Revenue equality linking `(spm pr).revenue μ` to
`SingleItemPricing.sequentialPostedPriceRevenue` at the identity order `1`. -/
theorem spm_revenue_eq_canonical (pr : Fin n → ℝ) :
    (spm pr).revenue μ = SingleItemPricing.sequentialPostedPriceRevenue μ 1 pr := rfl

/-- Under independent probability laws, offering prices in index order earns
`∑ᵢ prᵢ · Pr[Vᵢ ≥ prᵢ] · ∏_{j<i} Pr[Vⱼ < prⱼ]`. This is
`SingleItemPricing.sequentialPostedPriceRevenue_eq` at the identity order. -/
theorem spm_revenue (pr : Fin n → ℝ) :
    (spm pr).revenue μ =
      ∑ i, pr i * ((μ i).real (Ici (pr i)) *
        ∏ j ∈ Finset.univ.filter (· < i), (μ j).real (Iio (pr j))) := by
  rw [spm_revenue_eq_canonical, SingleItemPricing.sequentialPostedPriceRevenue_eq]
  rfl

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
