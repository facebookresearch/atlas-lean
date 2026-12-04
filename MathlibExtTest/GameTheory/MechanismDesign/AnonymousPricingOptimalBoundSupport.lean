/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
import Mathlib.Tactic.NormNum

/-! # A support-only mechanism under the `4 · AP` bound

Both bidders have the point mass at `3`, a regular law. Bidder `0` is offered the item when its
report is at least `3`, at price `2`; bidder `1` gets nothing. Among the support reports
`{3}` this is incentive compatible and individually rational, but it is not incentive compatible
on `[0, 3]`: type `5 / 2` gains `1 / 2` by reporting `3`. So the global theorem
`integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular` does not apply, while the support
version does. Payment slices are integrable at the support reports, so the interim rules used are
genuine expectations. The mechanism earns `2`; anonymous pricing earns at most `3`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private theorem acceptProb_dirac (a p : ℝ) :
    acceptProb (Measure.dirac a) p = if p ≤ a then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : p ≤ a <;> simp [Set.indicator, h]

private theorem quantilePrice_dirac (a : ℝ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (Measure.dirac a) q = a := by
  have hset : {v | q ≤ acceptProb (Measure.dirac a) v} = Iic a := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_dirac]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => hq.2⟩
    · exact ⟨fun h' => absurd h' (not_le.2 hq.1), fun h' => absurd h' h⟩
  rw [quantilePrice, hset, csSup_Iic]

private theorem isRegular_dirac (a : ℝ) : IsRegular (Measure.dirac a) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy u w hu hw huw => ?_⟩
  have hm : u * x + w * y ∈ Ioc (0 : ℝ) 1 := by
    simpa only [smul_eq_mul] using (convex_Ioc (0 : ℝ) 1) hx hy hu hw huw
  simp only [revenueCurve, smul_eq_mul, quantilePrice_dirac a hx, quantilePrice_dirac a hy,
    quantilePrice_dirac a hm]
  apply le_of_eq
  ring

private noncomputable abbrev ν : Fin 2 → Measure ℝ := fun _ => Measure.dirac 3

private noncomputable abbrev μ : Measure (Fin 2 → ℝ) := Measure.pi ν

private noncomputable def alloc (t : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (if 3 ≤ t 0 then 1 else 0) else 0

private noncomputable def pay (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := 2 * alloc t i

private abbrev S : Fin 2 → Set ℝ := fun _ => {3}

private theorem hpm : ∀ i, Measurable fun t => alloc t i := fun i => by
  unfold alloc
  split_ifs
  · exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const
  · exact measurable_const

private theorem hp : ∀ t i, alloc t i ∈ Icc (0 : ℝ) 1 := fun t i => by
  unfold alloc; split_ifs <;> norm_num

private theorem hfeas : ∀ t, ∑ i, alloc t i ≤ 1 := fun t => by
  simp only [Fin.sum_univ_two, alloc]
  split_ifs <;> simp_all

private theorem hpay_bound : ∀ t i, |pay t i| ≤ 2 := fun t i => by
  unfold pay alloc; split_ifs <;> norm_num

private theorem hpay_meas : ∀ i, Measurable fun t => pay t i := fun i => (hpm i).const_mul 2

private theorem hx : ∀ i, Integrable (fun t => pay t i) μ := fun i =>
  Integrable.of_bound (hpay_meas i).aestronglyMeasurable 2
    (ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (hpay_bound t i))

private theorem interimAlloc_eq (i : Fin 2) (s : ℝ) :
    interimAlloc μ alloc i s = if i = 0 then (if 3 ≤ s then 1 else 0) else 0 := by
  unfold interimAlloc alloc
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

private theorem interimPayment_eq (i : Fin 2) (s : ℝ) :
    interimPayment μ pay i s = 2 * interimAlloc μ alloc i s := by
  unfold interimPayment interimAlloc pay
  exact integral_const_mul _ _

-- Not incentive compatible on `[0, 3]`: type `5 / 2` gains by reporting `3`.
example : ¬ IsIncentiveCompatibleOn (interimAlloc μ alloc 0) (interimPayment μ pay 0) 0 3 := by
  intro h
  have := h 3 ⟨by norm_num, le_rfl⟩ (5 / 2) ⟨by norm_num, by norm_num⟩
  simp only [truthfulUtility, interimPayment_eq, interimAlloc_eq] at this
  norm_num at this

-- So the hypothesis of the global theorem fails.
example : ¬ ∀ i b, IsIncentiveCompatibleOn (interimAlloc μ alloc i) (interimPayment μ pay i) 0 b :=
  fun h => by
    have := h 0 3 3 ⟨by norm_num, le_rfl⟩ (5 / 2) ⟨by norm_num, by norm_num⟩
    simp only [truthfulUtility, interimPayment_eq, interimAlloc_eq] at this
    norm_num at this

private theorem hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc μ alloc i s -
    interimPayment μ pay i s ≤ truthfulUtility (interimAlloc μ alloc i) (interimPayment μ pay i) t := by
  rintro i s rfl t rfl
  exact le_rfl

private theorem hIR : ∀ i, ∀ t ∈ S i,
    0 ≤ truthfulUtility (interimAlloc μ alloc i) (interimPayment μ pay i) t := by
  rintro i t rfl
  simp only [truthfulUtility, interimPayment_eq, interimAlloc_eq]
  split_ifs <;> norm_num

private theorem hS : ∀ i, ν i (S i)ᶜ = 0 := fun _ => by simp

private theorem h0 : ∀ i, ν i (Iio 0) = 0 := fun _ => by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp

private theorem hslice : HasIntegrableReportSlices μ pay S :=
  hasIntegrableReportSlices_of_bounded hpay_meas hpay_bound S

private theorem hA : ∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂μ ≤ 3 := fun r hr => by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  simp only [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator,
    mem_Iio]
  split_ifs with h <;> norm_num
  linarith

-- The support-only `4 · AP` bound, with genuine expectations at the support reports.
example : ∫ t, ∑ i, pay t i ∂μ ≤ 4 * 3 :=
  integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support_of_slices ν h0
    (fun _ => isRegular_dirac 3) hS hpm hp hfeas hx hslice hIC hIR hA

example : ∫ t, ∑ i, pay t i ∂μ ≤
    4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support ν h0
    (fun _ => isRegular_dirac 3) hS hpm hp hfeas hx hIC hIR

-- Only the support report enters the revenue: bidder `0` pays its interim payment at `3`.
example : ∫ t, pay t 0 ∂μ = ∫ s in S 0, interimPayment μ pay 0 s ∂(ν 0) :=
  integral_payment_eq_setIntegral_interimPayment ν 0 (hS 0) (hx 0)

example : ∫ t, pay t 0 ∂μ = 2 := by
  rw [integral_payment_eq_setIntegral_interimPayment ν 0 (hS 0) (hx 0)]
  simp [interimPayment_eq, interimAlloc_eq]

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
