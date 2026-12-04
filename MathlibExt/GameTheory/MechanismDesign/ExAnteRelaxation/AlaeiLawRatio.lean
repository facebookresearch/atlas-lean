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

/-! # The anonymous-pricing benchmark and the exact ratio `ρ`

For independent laws `ν i` on `[0, ∞)`, the anonymous-pricing benchmark is the supremum of the
actual expected receipt over all common prices:

`AP(ν) = sup_p ∫ anonymousReceipt p d(∏ ν)`   (`anonymousPricingRevenue`).

* `bddAbove_expectedAnonymousRevenue`: for regular laws the receipts are bounded, so `AP` is a
  true least upper bound. Its finiteness follows from the regular-law bound for nonnegative
  prices and nonpositivity of revenue at negative prices.
* `integral_sum_payment_le_alaeiRho_mul_anonymousPricingRevenue_support`: a mechanism that is
  incentive compatible and individually rational only among the support reports of each bidder
  (`SupportEnvelope`) earns at most `ρ · AP(ν)`. The `…_of_slices` form adds integrability of the
  payment slice at every support report, under which the interim rules are ordinary expectations.
* `isLUB_exAnteRevenue_div_anonymousPricingRevenue`: over all finite families of independent
  regular laws on `[0, ∞)` with `0 < AP`, the ratio `EAR / AP` has least upper bound
  `ρ = 1 + V(Q⁻¹(1))`. The upper bound is `EAR ≤ ρ AP` by cross-multiplication; the lower bound
  uses the triangular grid laws of `AlaeiLawLower`, for which `1 - δ ≤ AP ≤ 1`.

Whether the supremum is attained by some finite family is not decided here.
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

/-- **The anonymous-pricing benchmark**: the supremum over common prices of the actual expected
receipt. -/
noncomputable def anonymousPricingRevenue (ν : ι → Measure ℝ) : ℝ :=
  sSup (range fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi ν)

/-- The nonnegative offers are bounded for regular buyers; a negative offer can only have
nonpositive revenue. This gives a finite upper bound for the full range of prices. -/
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

theorem expectedAnonymousRevenue_le_anonymousPricingRevenue (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    (p : ℝ) : ∫ v, anonymousReceipt p v ∂Measure.pi ν ≤ anonymousPricingRevenue ν :=
  le_csSup (bddAbove_expectedAnonymousRevenue ν h0 hreg) ⟨p, rfl⟩

/-- **`EAR ≤ ρ · AP`** for regular laws on `[0, ∞)`. -/
theorem exAnteRevenue_le_alaeiRho_mul_anonymousPricingRevenue (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) :
    exAnteRevenue (fun i => revenueCurve (ν i)) ≤ alaeiRho * anonymousPricingRevenue ν :=
  exAnteRevenue_revenueCurve_le_alaeiRho_mul ν h0 hreg fun p _ =>
    expectedAnonymousRevenue_le_anonymousPricingRevenue ν h0 hreg p

/-! ### Incentive compatibility on the support -/

variable [DecidableEq ι]

/-- **`OPT ≤ ρ · AP` with incentive compatibility on the support only.** Each bidder's interim
rules need only be incentive compatible and individually rational among the reports of a set
`S i` carrying `ν i`. -/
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

/-- **The faithful form.** As above, with the payment slice integrable at every support report,
so that every interim payment in `hIC` and `hIR` is the expected payment of that report. -/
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

/-- The ratios `EAR / AP` of finite families of independent regular laws on `[0, ∞)` with
positive (and, by `bddAbove_expectedAnonymousRevenue`, finite) anonymous-pricing benchmark. -/
def exAnteToAnonymousRatios : Set ℝ :=
  {x | ∃ (n : ℕ) (ν : Fin n → ProbabilityMeasure ℝ),
    (∀ i, (ν i : Measure ℝ) (Iio 0) = 0) ∧ (∀ i, IsRegular (ν i : Measure ℝ)) ∧
    0 < anonymousPricingRevenue (fun i => (ν i : Measure ℝ)) ∧
    x = exAnteRevenue (fun i => revenueCurve (ν i : Measure ℝ)) /
      anonymousPricingRevenue (fun i => (ν i : Measure ℝ))}

section Grid

variable {U us δ ζ : ℝ} {m : ℕ} (H : GridParams U us δ ζ m)
include H

theorem GridParams.anonymousPricingRevenue_le_one :
    anonymousPricingRevenue (fun i => (H.law i : Measure ℝ)) ≤ 1 :=
  csSup_le (range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact H.expectedAnonymousRevenue_le_one p)

/-- The top bidder alone gives `AP ≥ 1 - δ > 0`. -/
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

/-- **Theorem 1.1 of Alaei et al. for actual laws.** Over all finite families of independent
regular laws on `[0, ∞)` with positive anonymous-pricing benchmark, the least upper bound of
`EAR / AP` is `ρ = 1 + V(Q⁻¹(1))`. -/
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
