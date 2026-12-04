/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope

/-! # Optimal revenue is at most four times anonymous pricing, incentives on supports only

`AnonymousPricingOptimalBoundGeneral` bounds by `4 · AP` the revenue of mechanisms that are
Bayesian incentive compatible at every type and report in `[0, ∞)`. Here each bidder `i` is
given a set `S i` carrying its law (`ν i (S i)ᶜ = 0`), and the interim rules need only be
incentive compatible and individually rational among the reports in `S i`. The bound is the same
(`integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support`,
`integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support`).

The proof composes the support-restricted ex ante bound
`ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_support` (built on the menu-utility
envelope of `SupportEnvelope`) with the raw revenue curve, which majorizes feasible posted prices
(`ExAnteRelaxation.raw_revenueCurve_majorizes`), is concave for regular laws, and has an ex ante
program bounded by four times any bound on anonymous pricing
(`exAnteRevenue_le_four_mul_of_expectedAnonymousRevenue_le`).

## Carriers and the support

`S i` is any carrier of `ν i`: it need not be closed, measurable or minimal. The topological
support is one choice; a smaller carrier (for an atomic law, its atoms) weakens the incentive
hypothesis further, and `S i = Ici 0` recovers the hypotheses of the global theorem, since
`ν i (Iio 0) = 0`. Types and reports outside `S i` are unconstrained: the mechanism's interim
rules there may violate incentive compatibility. The ex post rules are never modified, so
feasibility and payments are those of the actual mechanism.

## Report slices

Only reports in `S i` enter `hIC` and `hIR`, so `HasIntegrableReportSlices (Measure.pi ν) x S`
(payment slices integrable at the reports in `S i` only) makes every interim payment used a
genuine expected payment (`…_of_slices`). Revenue itself is the expected interim payment over
the carrier (`integral_payment_eq_setIntegral_interimPayment`), so reports outside `S i` do not
contribute.

Regular laws have interval supports (a gap below the top of the support makes the raw revenue
curve jump down), so for them the restriction concerns types below and above the support; a
point mass at `3` already gives a mechanism that is incentive compatible on the support but not
on `[0, 3]` (see the test file).
-/

@[expose] public section

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Revenue is the expected interim payment over a carrier.** For a carrier `S i` of `ν i`
and an integrable payment, bidder `i`'s expected payment is the integral over the reports in
`S i` of its interim payment. -/
theorem integral_payment_eq_setIntegral_interimPayment (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {S : ι → Set ℝ} (i : ι) (hS : ν i (S i)ᶜ = 0)
    {x : (ι → ℝ) → ι → ℝ} (hx : Integrable (fun t => x t i) (Measure.pi ν)) :
    ∫ t, x t i ∂(Measure.pi ν) = ∫ s in S i, interimPayment (Measure.pi ν) x i s ∂(ν i) := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hS)]
  exact ExAnteRelaxation.integral_eq_integral_integral_update' ν i hx

/-- **OPT ≤ 4 · A for regular laws, incentives on supports.** Let each `S i` carry `ν i`. Any
bound `A` on the expected receipt of every nonnegative common price bounds by `4 * A` the
expected revenue of every ex post feasible mechanism whose interim rules are incentive
compatible and individually rational among the reports in each `S i`. -/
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
    exact exAnteRevenue_le_four_mul_of_expectedAnonymousRevenue_le ν h0 hreg hq0 hq hA
  exact (ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_support ν h0 hS hpm hp hfeas hx
    hIC hIR (R := fun i q => q * sSup {v | q ≤ (ν i).real (Ici v)})
    (fun i => (hreg i).concaveOn_Icc (h0 i))
    (fun i _ _ _ hq hcq => ExAnteRelaxation.raw_revenueCurve_majorizes (ν i) hq hcq)
    ⟨4 * A, hle⟩).trans (csSup_le (ExAnteRelaxation.exAnteValues_nonempty _) hle)

/-- **OPT ≤ 4 AP for regular laws, incentives on supports.** The bound against the
anonymous-pricing benchmark, the supremum over nonnegative common prices of the expected receipt
under the product law. -/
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

/-- **Faithful reading, any bound `A`.** The same inequality when every payment slice at every
report in `S i` is integrable. Allocation slices are always integrable
(`integrable_allocSlice`), so every interim rule entering `hIC` and `hIR` is then a genuine
expectation; reports outside `S i` are not used. -/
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

/-- **Faithful reading, OPT ≤ 4 AP, incentives on supports.** The benchmark form with every
payment slice at every report in `S i` integrable. -/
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
