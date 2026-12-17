/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope

/-! # A factor-four payment bound under carrier-restricted incentives

For independent nonnegative value laws with raw revenue curves concave on `(0, 1]`, each
feasible mechanism's expected total payment is at most four times the best common-price
revenue. Here the interim incentive inequalities compare reports and true types only when both
lie in a bidder's full-measure set `S i`; interim individual rationality is required there.
The result bounds each mechanism. It does not define optimal revenue as a virtual surplus or
assume a maximizing mechanism or price. A zero anonymous-pricing benchmark is allowed.

`S i` need not be the topological support. It may omit even an interior point of the support
if that point has probability zero. For a uniform value on `[0, 1]`, for example, deleting
`1/2` leaves a full-measure set. Reports outside the carrier are not ruled out by the mechanism;
the carrier hypotheses impose no incentive comparisons involving them. Ex post feasibility and
allocation bounds still apply at every profile. The proof extends interim rules, not the actual
ex post allocation or payment rule.

The interim payment is a Bochner integral, which equals zero by convention on a nonintegrable
report slice. Integrability of the payment under the product law alone need not give slice
integrability at every specified report. The `_of_slices` corollaries impose it for all reports
in `S i`, so each interim payment used in the incentive constraints is an expectation.

`ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_support` first bounds each mechanism
by the ex ante program. `exAnteObjective_le_four_mul_of_expectedAnonymousRevenue_le` bounds the
objective at each feasible quantile vector; taking the supremum gives the program bound.
Alaei, Hartline, Niazadeh, Pountourakis and Yuan, *Optimal Auctions vs. Anonymous Pricing*
(arXiv:1507.02615v1, Theorem 1.1), study the sharp ex ante comparison. The coarser factor four
here, with incentives restricted to arbitrary carriers, is not their sharp constant.
-/

@[expose] public section

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Expected payment over a full-measure carrier.** Let the bidders' joint law be the product of
finitely many probability laws `ν i`. For a fixed bidder `i`, suppose the complement of `S i`
has `ν i`-measure zero and its payment is integrable under the product law. Its expected payment
then equals the integral over `s ∈ S i`, with respect to `ν i`, of its interim payment at `s`.
The interim rule sets coordinate `i` to `s` and averages over the other bids; it is not a
conditional-expectation formula for arbitrary correlated values. -/
theorem integral_payment_eq_setIntegral_interimPayment (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {S : ι → Set ℝ} (i : ι) (hS : ν i (S i)ᶜ = 0)
    {x : (ι → ℝ) → ι → ℝ} (hx : Integrable (fun t => x t i) (Measure.pi ν)) :
    ∫ t, x t i ∂(Measure.pi ν) = ∫ s in S i, interimPayment (Measure.pi ν) x i s ∂(ν i) := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hS)]
  exact SingleParameter.integral_eq_integral_integral_update ν i hx

/-- **A common-price cap under carrier incentives.**
Let finitely many independent bidders have nonnegative values with probability laws `ν i`
whose raw revenue curves are concave on `(0, 1]`. For each `i`, let `S i` have complement of
`ν i`-measure zero. Let each allocation probability be measurable and in `[0, 1]`, with the sum
at most one at every profile, and let each bidder's payment be integrable under the joint law.
Assume interim incentive compatibility for every true type and every report in `S i` and
interim individual rationality for every type in `S i`.
If `A` bounds the expected receipt from each common price `r ≥ 0`, expected total payment is
at most `4 * A`.
The interim-payment terms here use the Bochner integral, with value zero on a nonintegrable
slice; this statement does not require integrability at every report in `S i`. -/
theorem integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {S : ι → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤
      truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    {A : ℝ} (hA : ∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ A) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 4 * A := by
  have hle : ∀ y ∈ ExAnteRelaxation.exAnteValues
      (fun i q => q * sSup {v | q ≤ (ν i).real (Ici v)}), y ≤ 4 * A := by
    rintro _ ⟨q, ⟨hq0, hq⟩, rfl⟩
    exact exAnteObjective_le_four_mul_of_expectedAnonymousRevenue_le ν h0 hreg hq0 hq hA
  exact (ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_support ν h0 hS hpm hp hfeas hx
    hIC hIR (R := fun i q => q * sSup {v | q ≤ (ν i).real (Ici v)})
    (fun i => (hreg i).concaveOn_Icc (h0 i))
    (fun i _ _ _ hq hcq => ExAnteRelaxation.raw_revenueCurve_majorizes (ν i) hq hcq)
    ⟨4 * A, hle⟩).trans (csSup_le (ExAnteRelaxation.exAnteValues_nonempty _) hle)

/-- **The anonymous-pricing benchmark under carrier incentives.**
Let finitely many independent bidders have nonnegative values with probability laws `ν i`
whose raw revenue curves are concave on `(0, 1]`. For each `i`, let `S i` have complement of
`ν i`-measure zero. Let each allocation probability be measurable and in `[0, 1]`, with the sum
at most one at every profile, and let each bidder's payment be integrable under the joint law.
Assume interim incentive compatibility for every true type and every report in `S i` and
interim individual rationality for every type in `S i`.
Expected total payment is at most four times the supremum, over common prices `r ≥ 0`, of the
expected common-price receipts under the product law. No positive lower bound on that supremum
is required.
The interim-payment terms here use the Bochner integral, with value zero on a nonintegrable
slice; this statement does not require integrability at every report in `S i`. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {S : ι → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤
      truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi ν) '' Ici 0) :=
  integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support ν h0 hreg hS hpm hp hfeas
    hx hIC hIR (fun r hr => le_csSup (bddAbove_expectedAnonymousRevenue_of_isRegular ν h0 hreg)
      ⟨r, hr, rfl⟩)

/-- **A common-price cap with integrable legal-report slices.**
Let finitely many independent bidders have nonnegative values with probability laws `ν i`
whose raw revenue curves are concave on `(0, 1]`. For each `i`, let `S i` have complement of
`ν i`-measure zero. Let each allocation probability be measurable and in `[0, 1]`, with the sum
at most one at every profile, and let each bidder's payment be integrable under the joint law.
Assume interim incentive compatibility for every true type and every report in `S i` and
interim individual rationality for every type in `S i`.
Assume also that each payment slice obtained by fixing bidder `i`'s report to `s` is integrable
for every `s ∈ S i`. Thus the interim payments at all reports in the incentive hypotheses are
genuine expectations.
If `A` bounds the expected receipt from each common price `r ≥ 0`, expected total payment is
at most `4 * A`. -/
theorem integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support_of_slices
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {S : ι → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hslice : HasIntegrableReportSlices (Measure.pi ν) x S)
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤
      truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    {A : ℝ} (hA : ∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ A) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 4 * A :=
  integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support ν h0 hreg hS hpm hp hfeas
    hx hIC hIR hA

/-- **The anonymous-pricing benchmark with integrable legal-report slices.**
Let finitely many independent bidders have nonnegative values with probability laws `ν i`
whose raw revenue curves are concave on `(0, 1]`. For each `i`, let `S i` have complement of
`ν i`-measure zero. Let each allocation probability be measurable and in `[0, 1]`, with the sum
at most one at every profile, and let each bidder's payment be integrable under the joint law.
Assume interim incentive compatibility for every true type and every report in `S i` and
interim individual rationality for every type in `S i`.
Assume also that each payment slice obtained by fixing bidder `i`'s report to `s` is integrable
for every `s ∈ S i`. Thus the interim payments at all reports in the incentive hypotheses are
genuine expectations.
Expected total payment is at most four times the supremum, over common prices `r ≥ 0`, of the
expected common-price receipts under the product law. No positive lower bound on that supremum
is required. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support_of_slices
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) {S : ι → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hslice : HasIntegrableReportSlices (Measure.pi ν) x S)
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤
      truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi ν) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support ν h0 hreg hS hpm hp
    hfeas hx hIC hIR

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
