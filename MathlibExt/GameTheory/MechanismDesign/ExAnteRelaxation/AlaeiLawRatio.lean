/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLawLower
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The sharp ex ante to anonymous-pricing ratio

`anonymousPricingRevenue` takes the real `sSup` of all common-price receipt integrals against the
product of the supplied measures. It is zero by convention for an unbounded range, not a real least
upper bound in that case. For a finite family of independent nonnegative regular probability laws
the range is bounded above, so the definition is the least upper bound of expected receipts.

For these laws the ex ante relaxation is at most `ρ` times anonymous pricing. The mechanism
corollaries bound the expected total payment of each given feasible mechanism with measurable
allocations, integrable payments, and truthful reporting and participation on full-measure
carriers. The slice version also requires integrability at every report in each carrier.

Across the families with positive anonymous-pricing benchmark, the least upper bound of the
ratios of the ex ante relaxation to that benchmark is `ρ`. Finite triangular families approach
this bound; a maximizing family is not asserted.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions
vs. anonymous pricing,” arXiv:1507.02615v1, Theorem 1.1 (p. 2). Section 2, equations (2) and
(3), writes the per-instance benchmarks as maxima. Here both are suprema; no maximizing
price or allocation of sale probabilities is assumed. The constant is the symbolic `1 +
V(Q⁻¹(1))` with threshold above one. In this library `Real.exp 1 < alaeiRho`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set MeasureTheory Finset
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (HasIntegrableReportSlices bddAbove_expectedAnonymousRevenue_of_isRegular)
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (acceptProb quantilePrice revenueCurve IsRegular anonymousReceipt acceptProb_nonneg
    acceptProb_le_one bddAbove_setOf_le_acceptProb)

variable {ι : Type*} [Fintype ι]

/-- For a finite family of measures this is the real `sSup` of the integrals of
`anonymousReceipt` against the product measure over all real common prices. For probability
marginals these are expected receipts. If the range is unbounded above the result is zero by
convention, not a least upper bound. Boundedness for nonnegative regular probability laws is
proved separately. -/
noncomputable def anonymousPricingRevenue (ν : ι → Measure ℝ) : ℝ :=
  sSup (range fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi ν)

/-- For a finite family of independent probability laws on `[0, ∞)` with concave raw revenue
curves on `(0, 1]`, the common-price expected receipts are bounded above over all real
prices. Nonnegative offers use the regular-law bound and negative offers earn nonpositive
receipts. The range is nonempty, so its real supremum is a least upper bound, not
necessarily a maximum. -/
theorem bddAbove_expectedAnonymousRevenue (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) :
    BddAbove (range fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi ν) := by
  obtain ⟨B, hB⟩ :=
    bddAbove_expectedAnonymousRevenue_of_isRegular ν h0 hreg
  refine ⟨max 0 B, ?_⟩
  rintro _ ⟨p, rfl⟩
  change (∫ v, anonymousReceipt p v ∂Measure.pi ν) ≤ max 0 B
  rcases le_or_gt 0 p with hp | hp
  · exact (hB ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  · refine (integral_nonpos fun v => ?_).trans (le_max_left _ _)
    classical
    change anonymousReceipt p v ≤ (0 : ℝ)
    unfold anonymousReceipt
    split_ifs <;> linarith

/-- For a finite family of independent probability laws on `[0, ∞)` with concave raw revenue
curves on `(0, 1]`, the expected receipt at each real common price is at most the real
common-price benchmark. -/
theorem expectedAnonymousRevenue_le_anonymousPricingRevenue (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    (p : ℝ) : ∫ v, anonymousReceipt p v ∂Measure.pi ν ≤ anonymousPricingRevenue ν :=
  le_csSup (bddAbove_expectedAnonymousRevenue ν h0 hreg) ⟨p, rfl⟩

/-- For a finite family of independent probability laws on `[0, ∞)` with concave raw revenue
curves on `(0, 1]`, the ex ante relaxation is at most `ρ` times the common-price benchmark.
Neither supremum must be attained and the comparison does not divide by the benchmark.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions
vs. anonymous pricing,” arXiv:1507.02615v1, Theorem 1.1 (p. 2). Section 2, equations (2) and
(3), writes the per-instance benchmarks as maxima. Here both are suprema; no maximizing
price or allocation of sale probabilities is assumed. The constant is the symbolic `1 +
V(Q⁻¹(1))` with threshold above one. In this library `Real.exp 1 < alaeiRho`. -/
theorem exAnteRevenue_le_alaeiRho_mul_anonymousPricingRevenue (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) :
    exAnteRevenue (fun i => revenueCurve (ν i)) ≤ alaeiRho * anonymousPricingRevenue ν :=
  exAnteRevenue_revenueCurve_le_alaeiRho_mul ν h0 hreg fun p _ =>
    expectedAnonymousRevenue_le_anonymousPricingRevenue ν h0 hreg p

/-! ### Incentive compatibility on the support -/

variable [DecidableEq ι]

/-- For a finite family of independent probability laws on `[0, ∞)` with concave raw revenue
curves on `(0, 1]`, consider a single-item mechanism with measurable allocations in `[0,1]`
whose sum is at most one at every profile, and signed payments integrable against the
product law. In each full-measure carrier every true type prefers its truthful report to
every alternative report in the carrier and has nonnegative truthful interim utility. The
expected sum of this mechanism’s payments is at most `ρ` times the real common-price
benchmark. Joint integrability gives integrable slices only almost everywhere; a
nonintegrable payment slice in the incentive conditions has Bochner integral zero by
convention. -/
theorem integral_sum_payment_le_alaeiRho_mul_anonymousPricingRevenue_support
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
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ alaeiRho * anonymousPricingRevenue ν := by
  have hM := fun r (_ : 0 < r) => expectedAnonymousRevenue_le_anonymousPricingRevenue ν h0 hreg r
  have hbdd : BddAbove (exAnteValues fun i => revenueCurve (ν i)) := by
    refine ⟨alaeiRho * anonymousPricingRevenue ν, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact sum_revenueCurve_le_alaeiRho_mul ν h0 hreg hM hq
  exact (integral_sum_payment_le_exAnteRevenue_support ν h0 hS hpm hp hfeas hx hIC hIR
    (fun i => (hreg i).concaveOn_Icc (h0 i))
    (fun i _ _ _ hq hcq => raw_revenueCurve_majorizes (ν i) hq hcq) hbdd).trans
    (exAnteRevenue_revenueCurve_le_alaeiRho_mul ν h0 hreg hM)

/-- For a finite family of independent probability laws on `[0, ∞)` with concave raw revenue
curves on `(0, 1]`, consider a single-item mechanism with measurable allocations in `[0,1]`
whose sum is at most one at every profile, and signed payments integrable against the
product law. In each full-measure carrier every true type prefers its truthful report to
every alternative report in the carrier and has nonnegative truthful interim utility. Also
assume that the payment slice at every own report in the carrier is integrable, so its
interim payment is an expectation. The expected sum of this mechanism’s payments is at most
`ρ` times the real common-price benchmark. No incentives outside the carriers are asserted. -/
theorem integral_sum_payment_le_alaeiRho_mul_anonymousPricingRevenue_support_of_slices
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
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ alaeiRho * anonymousPricingRevenue ν :=
  integral_sum_payment_le_alaeiRho_mul_anonymousPricingRevenue_support ν h0 hreg hS hpm hp hfeas
    hx hIC hIR

/-! ### The exact ratio -/

/-- The set of ex ante to anonymous-pricing ratios for finite families of independent,
nonnegative, regular probability laws with positive anonymous-pricing benchmark. Both
per-instance benchmarks are suprema. The denominator is finite by the regular-law bound;
zero denominators are excluded.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions
vs. anonymous pricing,” arXiv:1507.02615v1, Theorem 1.1 (p. 2). Section 2, equations (2) and
(3), writes the per-instance benchmarks as maxima. Here both are suprema; no maximizing
price or allocation of sale probabilities is assumed. The constant is the symbolic `1 +
V(Q⁻¹(1))` with threshold above one. In this library `Real.exp 1 < alaeiRho`. -/
def exAnteToAnonymousRatios : Set ℝ :=
  {x | ∃ (n : ℕ) (ν : Fin n → ProbabilityMeasure ℝ),
    (∀ i, (ν i : Measure ℝ) (Iio 0) = 0) ∧ (∀ i, IsRegular (ν i : Measure ℝ)) ∧
    0 < anonymousPricingRevenue (fun i => (ν i : Measure ℝ)) ∧
    x = exAnteRevenue (fun i => revenueCurve (ν i : Measure ℝ)) /
      anonymousPricingRevenue (fun i => (ν i : Measure ℝ))}

section Grid

variable {U us δ ζ : ℝ} {m : ℕ} (H : GridParams U us δ ζ m)
include H

/-- For the `m + 1` independent triangular buyers of a `GridParams` instance, the supremum of
the common-price expected receipts is at most one. No price attaining one is required. -/
theorem GridParams.anonymousPricingRevenue_le_one :
    anonymousPricingRevenue (fun i => (H.law i : Measure ℝ)) ≤ 1 :=
  csSup_le (range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact H.expectedAnonymousRevenue_le_one p)

/-- The common-price benchmark of the finite triangular buyers in a `GridParams` instance is
strictly positive. This allows division by that benchmark. -/
theorem GridParams.anonymousPricingRevenue_pos :
    0 < anonymousPricingRevenue (fun i => (H.law i : Measure ℝ)) := by
  have hv := H.value_pos 0
  have hge : (1 / δ - 1) * δ ≤
      ∫ v, anonymousReceipt (gridValue U us δ m 0) v
        ∂Measure.pi (fun i => (H.law i : Measure ℝ)) := by
    rw [expectedAnonymousRevenue_eq_priceRev]
    have heq : (fun i => acceptProb (H.law i : Measure ℝ) (gridValue U us δ m 0)) =
        fun i => triSale (gridValue U us δ m i) (gridCap U us δ ζ m i) (gridValue U us δ m 0) := by
      funext i
      exact acceptProb_triLaw_triParamOf _ _ _ hv
    rw [heq]
    have := mul_le_triPriceRev (fun i => (H.value_pos i).le)
      (fun i => ⟨(H.cap_pos i).le, (H.cap_lt_one i).le⟩) 0 hv
    simpa [gridValue, gridCap, triPriceRev] using this
  rw [H.top_rev] at hge
  have hδ1 : δ < 1 := by have := H.cap_lt_one 0; simpa [gridCap] using this
  exact lt_of_lt_of_le (by linarith) (hge.trans (le_csSup
    (bddAbove_expectedAnonymousRevenue _ H.law_Iio_zero H.law_isRegular) ⟨_, rfl⟩))

end Grid

/-- The least upper bound of the ratios `EAR / AP` over all finite families of independent,
nonnegative regular probability laws with positive `AP` is `ρ`. The numerator is the ex ante
relaxation, not the optimal auction’s revenue. The result does not assert that a finite
family achieves the ratio.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions
vs. anonymous pricing,” arXiv:1507.02615v1, Theorem 1.1 (p. 2). Section 2, equations (2) and
(3), writes the per-instance benchmarks as maxima. Here both are suprema; no maximizing
price or allocation of sale probabilities is assumed. The constant is the symbolic `1 +
V(Q⁻¹(1))` with threshold above one. In this library `Real.exp 1 < alaeiRho`. -/
theorem isLUB_exAnteRevenue_div_anonymousPricingRevenue :
    IsLUB exAnteToAnonymousRatios alaeiRho := by
  constructor
  · rintro _ ⟨n, ν, h0, hreg, hAP, rfl⟩
    rw [div_le_iff₀ hAP]
    exact exAnteRevenue_le_alaeiRho_mul_anonymousPricingRevenue _ h0 hreg
  · intro b hb
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hρ := two_le_alaeiRho
    set ε' := min (ε / 2) 1
    have hε' : 0 < ε' := lt_min (half_pos hε) one_pos
    obtain ⟨U, us, δ, ζ, m, H, hge⟩ := exists_gridParams_ge hε'
    have hEAR := hge.trans H.exAnteRevenue_law_ge
    have hAP0 := H.anonymousPricingRevenue_pos
    have hAP1 := H.anonymousPricingRevenue_le_one
    have hmem : exAnteRevenue (fun i => revenueCurve (H.law i : Measure ℝ)) /
        anonymousPricingRevenue (fun i => (H.law i : Measure ℝ)) ∈ exAnteToAnonymousRatios :=
      ⟨m + 1, H.law, H.law_Iio_zero, H.law_isRegular, hAP0, rfl⟩
    have hdiv : exAnteRevenue (fun i => revenueCurve (H.law i : Measure ℝ)) ≤
        exAnteRevenue (fun i => revenueCurve (H.law i : Measure ℝ)) /
          anonymousPricingRevenue (fun i => (H.law i : Measure ℝ)) := by
      rw [le_div_iff₀ hAP0]
      have : 0 ≤ exAnteRevenue (fun i => revenueCurve (H.law i : Measure ℝ)) := by
        linarith [min_le_right (ε / 2) 1]
      nlinarith
    have := hb hmem
    linarith [min_le_left (ε / 2) 1]

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
