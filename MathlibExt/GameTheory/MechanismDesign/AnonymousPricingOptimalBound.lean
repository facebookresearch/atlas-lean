/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Acceptance
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
import MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing

/-! # Revenue at most four times anonymous pricing (compact density case)

**Specialization.** Values are independent, bidder `i`'s value having a continuous positive
density `f i` on a compact interval `[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`
(`SingleParameter.valueLaw`). Regularity is assumed: each bidder's revenue curve `R i`
(`ExAnteRelaxation.IsDensityRevenueCurve`) is concave on `[0, 1]`.

Every mechanism with measurable allocation probabilities that are ex post feasible at every
profile, jointly integrable payments, interim rules incentive compatible for types and reports
in `[a i, b i]` and nonnegative interim utility at the lowest type `a i` has expected revenue
under the product law at most four times the expected revenue of the best nonnegative common
posted price (the supremum over actual posted prices). The bound is stated for each mechanism;
no optimal-revenue object is defined:

`∫ ∑ i, x t i ≤ 4 * sSup {∫ anonymousReceipt r ∂(Measure.pi μ) | 0 ≤ r}`.

**Relation to the carrier theorems.** These bounds are the compact-density instances of
`AnonymousPricingOptimalBoundSupport`, which proves the same factor-four bound for arbitrary
independent nonnegative value laws whose own price-posting curves are concave (`IsRegular`, raw
regularity of the law), with incentive compatibility among types and reports in a full-measure
carrier `S i` and individual rationality on all of `S i`. Here the laws are `valueLaw f a b`, the
carriers are `[a i, b i]`, which have full measure, and the benchmark is the same supremum over all
nonnegative common prices (prices above every `b i` earn nothing). Raw regularity of
`valueLaw f a b i` is derived from the supplied concave density revenue curve, whose values agree on
`(0, 1]` with the law's own curve (`revenueCurve_eq_of_acceptProb_eq` fed by
`ExAnteRelaxation.exists_acceptProb_eq_of_isDensityRevenueCurve`); it is density regularity, not raw
regularity, that is assumed. Individual rationality on `[a i, b i]` follows from individual
rationality at the lowest type `a i` and incentive compatibility, since interim allocations are
nonnegative (`IsIncentiveCompatibleOn.utility_nonneg_of_lowest`). What these statements add is the
density form of the regularity hypothesis and participation required only at the lowest type. Laws
with atoms or unbounded support are covered by `AnonymousPricingOptimalBoundSupport` directly, and
by `AnonymousPricingOptimalBoundGeneral` under incentive compatibility on all of `[0, ∞)`.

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

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions vs.
anonymous pricing”, arXiv:1507.02615v1 (2015), §2 (revenue curves, regularity, the ex ante
relaxation) and Theorem 1.1; *Games and Economic Behavior* 118 (2019). Their Theorem 1.1 shows
that for independent regular values the worst-case ratio of ex ante relaxation revenue to
optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, evaluated numerically as `e ≈ 2.718`, and
the introduction derives the same factor for the optimal auction against anonymous pricing
without claiming it is tight there. The constant four here comes from a coarse threshold/chord
argument, through the ex ante relaxation bound of the carrier theorems; neither `e` nor any
tightness is formalized.
-/

@[expose] public section

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (IsDensityRevenueCurve
  exists_acceptProb_eq_of_isDensityRevenueCurve valueLaw_Iio_zero valueLaw_real_Ici_of_lt)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {ι : Type*} [Fintype ι]

/-- **The anonymous-pricing receipts are bounded above, compact densities.** For finitely many
independent values, bidder `i`'s value having a continuous positive density `f i` on `[a i, b i]`
with `a i < b i` and `∫ f i = 1`, the expected receipts under the product law of the nonnegative
common prices form a set bounded above, by `∑ i, |b i|`: a price above every `b i` earns nothing,
and a price `r` never earns more than `r`. This is an elementary bound used by the proofs, not a
result of the source paper. -/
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

/-- **Revenue at most four times any bound on anonymous receipts, compact densities.** For finitely
many independent values, bidder `i`'s value having a continuous positive density `f i` on
`[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`, let each `R i` be a density revenue curve of
`f i` (`R i (S v) = v * S v` at every price `v ∈ [a i, b i]`, `S v` the sale probability) that is
concave on `[0, 1]`. Consider a mechanism with a measurable allocation rule `p` that is ex post
feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are jointly
integrable under the product law, interim rules that are incentive compatible for all types and
reports in `[a i, b i]`, and nonnegative interim utility at the lowest type `a i`. The interim
payment at a report is the Bochner integral of its payment slice, `0` by convention where that slice
is not integrable, so `hIC` and `hIR` constrain that value at such reports. If `A` bounds the
expected receipt of every nonnegative common price, the expected revenue of the mechanism is at most
`4 * A`. It is the compact-density instance of
`integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support`, with carriers `[a i, b i]`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1, as background: for independent regular values, the worst-case
ratio of ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which
the authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction
revenue is at most that factor times optimal anonymous-pricing revenue and does not claim the factor
is sharp there. The result here is a coarser factor four for compact positive densities; neither `e`
nor any sharpness is formalized. -/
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
  have hagree : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (valueLaw f a b i) q = R i q :=
    fun i q hq => by
      obtain ⟨v, hv, hlt, hRv⟩ :=
        exists_acceptProb_eq_of_isDensityRevenueCurve f a b i (hab i) (hfc i) (hfpos i)
          (hf1 i) (hRc i) hq
      exact revenueCurve_eq_of_acceptProb_eq hv hlt hRv
  have hreg : ∀ i, IsRegular (valueLaw f a b i) := fun i =>
    (((hR i).subset Ioc_subset_Icc_self (convex_Ioc 0 1))).congr
      (fun q hq => (hagree i q hq).symm)
  exact integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support (valueLaw f a b)
    (fun i => valueLaw_Iio_zero f a b i (ha i)) hreg (S := fun i => Icc (a i) (b i))
    (fun i => UnitDemandPricing.RegularValues.valueLaw_compl_Icc i) hpm hp hfeas hx
    (fun i => hIC i)
    (fun i _ ht => (hIC i).utility_nonneg_of_lowest
      (fun s _ => (ExAnteRelaxation.interimAlloc_mem_Icc (valueLaw f a b) hpm hp i s).1)
      (hIR i) ht)
    hA

/-- **Revenue at most four times the anonymous-pricing benchmark, compact densities.** For finitely
many independent values, bidder `i`'s value having a continuous positive density `f i` on
`[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`, let each `R i` be a density revenue curve of
`f i` that is concave on `[0, 1]`. Consider a mechanism with a measurable allocation rule `p` that
is ex post feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are
jointly integrable under the product law, interim rules that are incentive compatible for all types
and reports in `[a i, b i]`, and nonnegative interim utility at the lowest type `a i`. The interim
payment at a report is the Bochner integral of its payment slice, `0` by convention where that slice
is not integrable, so `hIC` and `hIR` constrain that value at such reports. Then the expected
revenue of the mechanism is at most four times the anonymous-pricing benchmark, the real supremum of
the expected receipts of the nonnegative common prices under the product law; that set is bounded
above (`bddAbove_expectedAnonymousRevenue_valueLaw`). It is the compact-density instance of
`integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support`, with carriers
`[a i, b i]`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1, as background: for independent regular values, the worst-case
ratio of ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which
the authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction
revenue is at most that factor times optimal anonymous-pricing revenue and does not claim the factor
is sharp there. The result here is a coarser factor four for compact positive densities; neither `e`
nor any sharpness is formalized. -/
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

/-- **Revenue at most four times anonymous pricing, compact densities, integrable slices.** For
finitely many independent values, bidder `i`'s value having a continuous positive density `f i` on
`[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`, let each `R i` be a density revenue curve of
`f i` that is concave on `[0, 1]`. Consider a mechanism with a measurable allocation rule `p` that
is ex post feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are
jointly integrable under the product law, interim rules that are incentive compatible for all types
and reports in `[a i, b i]`, and nonnegative interim utility at the lowest type `a i`. In addition,
the payment slice `t ↦ x (update t i s) i` is integrable at every report `s ∈ [a i, b i]`, so the
interim payment at every legal report is the expected payment and `hIC`, `hIR` are the Bayesian
incentive and participation constraints. Then the expected revenue of the mechanism is at most four
times the anonymous-pricing benchmark, the real supremum of the expected receipts of the nonnegative
common prices under the product law. It is the compact-density instance of
`integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support_of_slices`, with
carriers `[a i, b i]`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1, as background: for independent regular values, the worst-case
ratio of ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which
the authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction
revenue is at most that factor times optimal anonymous-pricing revenue and does not claim the factor
is sharp there. The result here is a coarser factor four for compact positive densities; neither `e`
nor any sharpness is formalized. -/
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
