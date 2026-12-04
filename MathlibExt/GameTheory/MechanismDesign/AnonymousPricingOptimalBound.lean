/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Acceptance

/-! # Optimal revenue is at most four times anonymous pricing (compact density case)

**Specialization.** Values are independent, bidder `i`'s value having a continuous positive
density `f i` on a compact interval `[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`
(`SingleParameter.valueLaw`). Regularity is concavity on `[0, 1]` of the bidder's revenue
curve `R i` (`ExAnteRelaxation.IsDensityRevenueCurve`). For raw-regular laws with atoms or
unbounded support, `AnonymousPricingOptimalBoundGeneral` gives the bound when incentive
compatibility holds on the entire nonnegative report space.

Every ex post feasible, Bayesian incentive-compatible, interim individually rational
mechanism, with measurable allocation probabilities and integrable payments, has expected
revenue under the product law at most four times the expected revenue of the best
nonnegative common posted price (the supremum over actual posted prices):

`∫ ∑ i, x t i ≤ 4 * sSup {∫ anonymousReceipt r ∂(Measure.pi μ) | 0 ≤ r}`.

The proof chains the ex ante relaxation bound (`OPT ≤ EAR`,
`ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_of_regular`), the identification of
the given curves with the laws' own price-posting curves (`revenueCurve_eq_of_acceptProb_eq`
fed by `ExAnteRelaxation.exists_acceptProb_eq_of_isDensityRevenueCurve`), the threshold/chord
bound `EAR ≤ 4 AP` and the product formula for the expected anonymous receipt. Boundedness
of the ex ante program and of the anonymous-pricing revenues is proved, not assumed.

**Reports and integrability.** Reports and types range over `[a i, b i]`, the support:
incentive compatibility is `IsIncentiveCompatibleOn … (a i) (b i)` and individual rationality
is at the lowest type `a i`. Payments are assumed jointly Bochner integrable under the product
law (`hx`). The interim payment at a report `s` is the Bochner integral of the report slice
`t ↦ x (update t i s) i`; joint integrability makes that slice integrable only for almost every
`s ∈ [a i, b i]`, and at a report where it is not integrable the interim payment is `0` by
convention. The theorems below hold as stated under joint integrability. The corollary
`integral_sum_payment_le_four_mul_anonymousPricing_of_slices` adds integrability of every
payment slice at every legal report (`HasIntegrableReportSlices … (fun i => Icc (a i) (b i))`),
under which `hIC` and `hIR` are the genuine Bayesian constraints; allocation slices are always
integrable (`integrable_allocSlice`).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous
pricing”, *Games and Economic Behavior* 118 (2019), §§2–4. The constant four comes from a
coarse threshold/chord argument, not from their sharp Thm 3.1.
-/

@[expose] public section

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (IsDensityRevenueCurve
  exists_acceptProb_eq_of_isDensityRevenueCurve valueLaw_Iio_zero valueLaw_real_Ici_of_lt)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {ι : Type*} [Fintype ι]

/-- Expected anonymous-pricing revenues over nonnegative prices are bounded for value laws
on compact intervals: a price above every support earns nothing, and a price `r` never earns
more than `r`. -/
theorem bddAbove_expectedAnonymousRevenue_valueLaw (f : ι → ℝ → ℝ) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1) :
    BddAbove ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) := by
  have : ∀ i, IsProbabilityMeasure (valueLaw f a b i) := fun i =>
    isProbabilityMeasure_valueLaw (hab i) (hfc i) (hfpos i) (hf1 i)
  refine ⟨∑ i, |b i|, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hB : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  change ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b) ≤ ∑ i, |b i|
  rw [expectedAnonymousRevenue_eq]
  have hprod0 : 0 ≤ ∏ i, (valueLaw f a b i).real (Iio r) :=
    Finset.prod_nonneg (fun i _ => measureReal_nonneg)
  rcases le_or_gt r (∑ i, |b i|) with hrB | hrB
  · nlinarith [mem_Ici.1 hr]
  · have hone : ∀ i, (valueLaw f a b i).real (Iio r) = 1 := fun i => by
      have hbi : b i < r := lt_of_le_of_lt ((le_abs_self (b i)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i))) hrB
      rw [real_Iio_eq_one_sub_acceptProb, acceptProb,
        valueLaw_real_Ici_of_lt f a b i hbi, sub_zero]
    simp [hone, hB]

variable [DecidableEq ι]

/-- **OPT ≤ 4 · A, compact positive-density specialization.** For independent regular
bidders with continuous positive densities on `[a i, b i]`, `0 ≤ a i`, any upper bound `A`
on the expected receipt of every nonnegative common price bounds the expected revenue of
every ex post feasible, BIC, interim IR mechanism by `4 * A`. Payments are jointly
integrable (`hx`); interim rules are slice integrals as in the module note. -/
theorem integral_sum_payment_le_four_mul_of_anonymous_le (f : ι → ℝ → ℝ) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i))
    {R : ι → ℝ → ℝ} (hRc : ∀ i, IsDensityRevenueCurve (f i) (a i) (b i) (R i))
    (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) {A : ℝ}
    (hA : ∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b) ≤ A) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤ 4 * A := by
  have : ∀ i, IsProbabilityMeasure (valueLaw f a b i) := fun i =>
    isProbabilityMeasure_valueLaw (hab i) (hfc i) (hfpos i) (hf1 i)
  have hR0 : ∀ i, R i 0 = 0 := fun i => (hRc i).apply_zero (hab i) (hf1 i)
  have hagree : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (valueLaw f a b i) q = R i q :=
    fun i q hq => by
      obtain ⟨v, hv, hlt, hRv⟩ :=
        exists_acceptProb_eq_of_isDensityRevenueCurve f a b i (hab i) (hfc i) (hfpos i)
          (hf1 i) (hRc i) hq
      exact revenueCurve_eq_of_acceptProb_eq hv hlt hRv
  have hreg : ∀ i, IsRegular (valueLaw f a b i) := fun i =>
    (((hR i).subset Ioc_subset_Icc_self (convex_Ioc 0 1))).congr
      (fun q hq => (hagree i q hq).symm)
  have h0 : ∀ i, valueLaw f a b i (Iio 0) = 0 := fun i => valueLaw_Iio_zero f a b i (ha i)
  have hle : ∀ y ∈ ExAnteRelaxation.exAnteValues R, y ≤ 4 * A := by
    rintro _ ⟨q, ⟨hq0, hq⟩, rfl⟩
    have hsum : ∑ i, R i (q i) = exAnteRevenue (valueLaw f a b) q := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases eq_or_lt_of_le (hq0 i) with h | h
      · rw [← h, hR0, revenueCurve, zero_mul]
      · exact (hagree i (q i) ⟨h, (Finset.single_le_sum (fun j _ => hq0 j)
          (Finset.mem_univ i)).trans hq⟩).symm
    change ∑ i, R i (q i) ≤ 4 * A
    rw [hsum]
    exact exAnteRevenue_le_four_mul_of_expectedAnonymousRevenue_le (valueLaw f a b) h0 hreg
      hq0 hq hA
  have hbdd : BddAbove (ExAnteRelaxation.exAnteValues R) := ⟨4 * A, hle⟩
  exact (ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_of_regular f a b hab hfc hfpos
    hf1 hpm hp hfeas hx hIC hIR hRc hR hbdd).trans
    (csSup_le (ExAnteRelaxation.exAnteValues_nonempty R) hle)

/-- **OPT ≤ 4 AP, compact positive-density specialization.** The bound against the
anonymous-pricing benchmark itself, the supremum over nonnegative common prices of the
expected receipt under the product law (proved bounded above). Joint integrability only;
see `integral_sum_payment_le_four_mul_anonymousPricing_of_slices` for the faithful reading. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing (f : ι → ℝ → ℝ) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i))
    {R : ι → ℝ → ℝ} (hRc : ∀ i, IsDensityRevenueCurve (f i) (a i) (b i) (R i))
    (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) :=
  integral_sum_payment_le_four_mul_of_anonymous_le f a b ha hab hfc hfpos hf1 hpm hp hfeas hx
    hIC hIR hRc hR (fun r hr => le_csSup
      (bddAbove_expectedAnonymousRevenue_valueLaw f a b hab hfc hfpos hf1) ⟨r, hr, rfl⟩)

/-- **Faithful reading, compact positive-density specialization.** The benchmark form when
every payment slice at every legal report `s ∈ [a i, b i]` is integrable, so that
`interimPayment` in `hIC` and `hIR` is the genuine expected payment at every report. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_slices (f : ι → ℝ → ℝ)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (_hslice : HasIntegrableReportSlices (Measure.pi (valueLaw f a b)) x
      (fun i => Icc (a i) (b i)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i))
    {R : ι → ℝ → ℝ} (hRc : ∀ i, IsDensityRevenueCurve (f i) (a i) (b i) (R i))
    (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing f a b ha hab hfc hfpos hf1 hpm hp hfeas hx
    hIC hIR hRc hR

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
