/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBound
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
import MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing

/-! # Revenue at most four times anonymous pricing, curve built from the law (compact densities)

`integral_sum_payment_le_four_mul_anonymousPricing` takes a curve `R i` with the defining
identity of a density revenue curve. Here no curve is supplied. For a value law
`valueLaw f a b i` with continuous positive density on `[a i, b i]`, `0 ≤ a i`, the two
regularity notions agree (`isRegular_valueLaw_iff`):

* `IsRegular (valueLaw f a b i)`: the law's own price-posting curve
  `q ↦ q * quantilePrice (valueLaw f a b i) q` is concave on `(0, 1]`;
* `ExAnteRelaxation.IsRegularDensity (f i) (a i) (b i)`: some density revenue curve, for
  instance the generalized-inverse curve `densityRevenueCurve`, is concave on `[0, 1]`.

The law's own curve is itself a density revenue curve, equal to `densityRevenueCurve` on
`[0, 1]`. The corollaries assume one of these equivalent regularity properties and are then
quantified over laws and mechanisms only; each bounds the expected revenue of one mechanism.
They are compact-density instances, through `AnonymousPricingOptimalBound`, of the carrier
theorems of `AnonymousPricingOptimalBoundSupport`, which assume raw regularity `IsRegular` of the
law, incentive compatibility on a full-measure carrier and participation on all of it; here the
carrier is `[a i, b i]` and participation is required only at the lowest type `a i`. Laws with
atoms or unbounded support are covered by those carrier theorems directly. The bridges
`revenueCurve_valueLaw_eq`, `isDensityRevenueCurve_revenueCurve_valueLaw` and
`isRegular_valueLaw_iff` are what this file adds.

Integrability conventions are those of `AnonymousPricingOptimalBound`: joint integrability of
payments (`hx`) for the main statements, and in addition integrability of every payment slice
at every legal report `s ∈ [a i, b i]` for the `…_of_slices` corollaries, under which the
interim rules in `hIC` and `hIR` are genuine expectations.
-/

@[expose] public section

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (IsDensityRevenueCurve
  IsRegularDensity densityRevenueCurve isDensityRevenueCurve_densityRevenueCurve survival_mem
  exists_acceptProb_eq_of_isDensityRevenueCurve valueLaw_Iio_zero)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {ι : Type*}

section Regularity

variable (f : ι → ℝ → ℝ) (a b : ι → ℝ) (i : ι)

/-- **The law's own curve agrees with every density revenue curve.** For a value law with a
continuous positive density `f i` on `[a i, b i]`, `a i < b i` and `∫ f i = 1`, the law's own
price-posting curve `revenueCurve (valueLaw f a b i)` equals every density revenue curve `R` of
`f i` at each quantile `q ∈ (0, 1]`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), §2: the revenue curve `R(q) = q · F⁻¹(1 - q)` of a bidder (revenue of selling
with probability exactly `q`) and regularity as concavity of that curve. The identification of the
two curves for compact positive densities is proved here; the paper does not state it. -/
theorem revenueCurve_valueLaw_eq (hab : a i < b i) (hfc : ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∫ t in a i..b i, f i t = 1)
    {R : ℝ → ℝ} (hR : IsDensityRevenueCurve (f i) (a i) (b i) R) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve (valueLaw f a b i) q = R q := by
  have := isProbabilityMeasure_valueLaw hab hfc hfpos hf1 (f := f)
  obtain ⟨v, hv, hlt, hRv⟩ :=
    exists_acceptProb_eq_of_isDensityRevenueCurve f a b i hab hfc hfpos hf1 hR hq
  exact revenueCurve_eq_of_acceptProb_eq hv hlt hRv

/-- **The law's own curve is a density revenue curve.** For a value law with a continuous positive
density `f i` on `[a i, b i]`, `a i < b i` and `∫ f i = 1`, the law's own price-posting curve takes
the value `v * S v` at the sale probability `S v` of every price `v ∈ [a i, b i]`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), §2: the revenue curve `R(q) = q · F⁻¹(1 - q)` of a bidder (revenue of selling
with probability exactly `q`) and regularity as concavity of that curve. The identification of the
two curves for compact positive densities is proved here; the paper does not state it. -/
theorem isDensityRevenueCurve_revenueCurve_valueLaw (hab : a i < b i)
    (hfc : ContinuousOn (f i) (Icc (a i) (b i))) (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t)
    (hf1 : ∫ t in a i..b i, f i t = 1) :
    IsDensityRevenueCurve (f i) (a i) (b i) (revenueCurve (valueLaw f a b i)) := by
  intro v hv
  have hR := isDensityRevenueCurve_densityRevenueCurve hfc hfpos (a := a i) (b := b i)
  have hmem := survival_mem hfc hfpos hf1 hab hv
  rcases eq_or_lt_of_le hmem.1 with h0 | h0
  · rw [← h0, revenueCurve, zero_mul, mul_zero]
  · rw [revenueCurve_valueLaw_eq f a b i hab hfc hfpos hf1 hR ⟨h0, hmem.2⟩]
    exact hR v hv

/-- **The two regularity notions agree** for a value law with a continuous positive density `f i` on
`[a i, b i]`, `0 ≤ a i < b i` and `∫ f i = 1`: concavity of the law's own price-posting curve on
`(0, 1]` (`IsRegular`) holds exactly when some density revenue curve of `f i` is concave on `[0, 1]`
(`IsRegularDensity`).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), §2: the revenue curve `R(q) = q · F⁻¹(1 - q)` of a bidder (revenue of selling
with probability exactly `q`) and regularity as concavity of that curve. The equivalence of the two
regularity notions for compact positive densities is proved here; the paper does not state it. -/
theorem isRegular_valueLaw_iff (ha : 0 ≤ a i) (hab : a i < b i)
    (hfc : ContinuousOn (f i) (Icc (a i) (b i))) (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t)
    (hf1 : ∫ t in a i..b i, f i t = 1) :
    IsRegular (valueLaw f a b i) ↔ IsRegularDensity (f i) (a i) (b i) := by
  have := isProbabilityMeasure_valueLaw hab hfc hfpos hf1 (f := f)
  constructor
  · intro h
    refine ⟨revenueCurve (valueLaw f a b i),
      isDensityRevenueCurve_revenueCurve_valueLaw f a b i hab hfc hfpos hf1,
      concaveOn_Icc_of_concaveOn_Ioc h (by simp [revenueCurve]) (fun q hq => ?_)⟩
    exact mul_nonneg hq.1.le (quantilePrice_nonneg (valueLaw_Iio_zero f a b i ha) hq.1 hq.2)
  · rintro ⟨R, hR, hconc⟩
    exact (hconc.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr
      (fun q hq => (revenueCurve_valueLaw_eq f a b i hab hfc hfpos hf1 hR hq).symm)

end Regularity

variable [Fintype ι] [DecidableEq ι]

/-- **Revenue at most four times the anonymous-pricing benchmark, regular densities.** For finitely
many independent values, bidder `i`'s value having a continuous positive density `f i` on
`[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`, whose own price-posting curves are concave on
`(0, 1]` (`IsRegular`), consider a mechanism with a measurable allocation rule `p` that is ex post
feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are jointly
integrable under the product law, interim rules that are incentive compatible for all types and
reports in `[a i, b i]`, and nonnegative interim utility at the lowest type `a i`. The interim
payment at a report is the Bochner integral of its payment slice, `0` by convention where that slice
is not integrable, so `hIC` and `hIR` constrain that value at such reports. Then the expected
revenue of the mechanism is at most four times the anonymous-pricing benchmark, the real supremum of
the expected receipts of the nonnegative common prices under the product law. No revenue curve is
supplied. It is the compact-density instance of
`integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support`, with carriers
`[a i, b i]`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1, as background: for independent regular values, the worst-case
ratio of ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which
the authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction
revenue is at most that factor times optimal anonymous-pricing revenue and does not claim the factor
is sharp there. The result here is a coarser factor four for compact positive densities; neither `e`
nor any sharpness is formalized. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular (f : ι → ℝ → ℝ)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, IsRegular (valueLaw f a b i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) := by
  have : ∀ i, IsProbabilityMeasure (valueLaw f a b i) := fun i =>
    isProbabilityMeasure_valueLaw (hab i) (hfc i) (hfpos i) (hf1 i)
  exact integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support (valueLaw f a b)
    (fun i => valueLaw_Iio_zero f a b i (ha i)) hreg (S := fun i => Icc (a i) (b i))
    (fun i => UnitDemandPricing.RegularValues.valueLaw_compl_Icc i) hpm hp hfeas hx
    (fun i => hIC i)
    (fun i _ ht => (hIC i).utility_nonneg_of_lowest
      (fun s _ => (ExAnteRelaxation.interimAlloc_mem_Icc (valueLaw f a b) hpm hp i s).1)
      (hIR i) ht)

/-- **Revenue at most four times the anonymous-pricing benchmark, density regularity.** For finitely
many independent values, bidder `i`'s value having a continuous positive density `f i` on
`[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`, each with some density revenue curve concave on
`[0, 1]` (`IsRegularDensity`), consider a mechanism with a measurable allocation rule `p` that is ex
post feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are jointly
integrable under the product law, interim rules that are incentive compatible for all types and
reports in `[a i, b i]`, and nonnegative interim utility at the lowest type `a i`. The interim
payment at a report is the Bochner integral of its payment slice, `0` by convention where that slice
is not integrable, so `hIC` and `hIR` constrain that value at such reports. Then the expected
revenue of the mechanism is at most four times the anonymous-pricing benchmark, the real supremum of
the expected receipts of the nonnegative common prices under the product law. No revenue curve is
supplied. It is the compact-density instance of
`integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support`, with carriers
`[a i, b i]`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1, as background: for independent regular values, the worst-case
ratio of ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which
the authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction
revenue is at most that factor times optimal anonymous-pricing revenue and does not claim the factor
is sharp there. The result here is a coarser factor four for compact positive densities; neither `e`
nor any sharpness is formalized. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegularDensity (f : ι → ℝ → ℝ)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, IsRegularDensity (f i) (a i) (b i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular f a b ha hab hfc hfpos hf1
    (fun i => (isRegular_valueLaw_iff f a b i (ha i) (hab i) (hfc i) (hfpos i) (hf1 i)).2 (hreg i))
    hpm hp hfeas hx hIC hIR

/-- **Revenue at most four times anonymous pricing, regular densities, integrable slices.** For
finitely many independent values, bidder `i`'s value having a continuous positive density `f i` on
`[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`, whose own price-posting curves are concave on
`(0, 1]` (`IsRegular`), consider a mechanism with a measurable allocation rule `p` that is ex post
feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are jointly
integrable under the product law, interim rules that are incentive compatible for all types and
reports in `[a i, b i]`, and nonnegative interim utility at the lowest type `a i`. In addition, the
payment slice `t ↦ x (update t i s) i` is integrable at every report `s ∈ [a i, b i]`, so the
interim payment at every legal report is the expected payment and `hIC`, `hIR` are the Bayesian
incentive and participation constraints. Then the expected revenue of the mechanism is at most four
times the anonymous-pricing benchmark, the real supremum of the expected receipts of the nonnegative
common prices under the product law. No revenue curve is supplied. It is the compact-density
instance of `integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support_of_slices`,
with carriers `[a i, b i]`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1, as background: for independent regular values, the worst-case
ratio of ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which
the authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction
revenue is at most that factor times optimal anonymous-pricing revenue and does not claim the factor
is sharp there. The result here is a coarser factor four for compact positive densities; neither `e`
nor any sharpness is formalized. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_of_slices
    (f : ι → ℝ → ℝ) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, IsRegular (valueLaw f a b i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (_hslice : HasIntegrableReportSlices (Measure.pi (valueLaw f a b)) x
      (fun i => Icc (a i) (b i)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) := by
  have : ∀ i, IsProbabilityMeasure (valueLaw f a b i) := fun i =>
    isProbabilityMeasure_valueLaw (hab i) (hfc i) (hfpos i) (hf1 i)
  exact integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support_of_slices
    (valueLaw f a b) (fun i => valueLaw_Iio_zero f a b i (ha i)) hreg
    (S := fun i => Icc (a i) (b i))
    (fun i => UnitDemandPricing.RegularValues.valueLaw_compl_Icc i) hpm hp hfeas hx _hslice
    (fun i => hIC i)
    (fun i _ ht => (hIC i).utility_nonneg_of_lowest
      (fun s _ => (ExAnteRelaxation.interimAlloc_mem_Icc (valueLaw f a b) hpm hp i s).1)
      (hIR i) ht)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
