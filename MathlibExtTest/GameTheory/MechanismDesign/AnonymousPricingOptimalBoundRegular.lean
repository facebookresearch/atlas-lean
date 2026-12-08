/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundRegular
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
import MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Client for the curve-free corollary with two independent uniform bidders on `[0, 1]`.

Regularity is stated for the law's own curve (`IsRegular (valueLaw …)`) and obtained from
`ExAnteRelaxation.uniform_isRegularDensity` through `isRegular_valueLaw_iff`. The law's own curve is
checked independently to be `q (1 - q)` on `(0, 1]`. The corollary is applied to the mechanism
offering price `1/2` to each bidder separately with allocation probability `1/2` on acceptance;
no revenue curve is supplied. Payment slices are integrable at every report, so the faithful
corollary applies too. -/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign (ExAnteRelaxation.interimAlloc_mem_Icc
  ExAnteRelaxation.valueLaw_Iio_zero UnitDemandPricing.RegularValues.valueLaw_compl_Icc)
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (uniform_isRegularDensity
  uniform_isDensityRevenueCurve uniformRevenueCurve)

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundRegular

noncomputable abbrev dens : Fin 2 → ℝ → ℝ := fun _ _ => 1
abbrev lo : Fin 2 → ℝ := fun _ => 0
abbrev hi : Fin 2 → ℝ := fun _ => 1

theorem hab : ∀ i : Fin 2, lo i < hi i := fun _ => one_pos
theorem hfc : ∀ i, ContinuousOn (dens i) (Icc (lo i) (hi i)) := fun _ => continuousOn_const
theorem hfpos : ∀ i, ∀ t ∈ Icc (lo i) (hi i), 0 < dens i t := fun _ _ _ => one_pos
theorem hf1 : ∀ i, ∫ t in lo i..hi i, dens i t = 1 := fun _ => by simp

/-- The law's own curve is regular, from the density notion. -/
theorem hreg : ∀ i, IsRegular (valueLaw dens lo hi i) := fun i =>
  (isRegular_valueLaw_iff dens lo hi i le_rfl (hab i) (hfc i) (hfpos i) (hf1 i)).2
    uniform_isRegularDensity

/-- Independent check: the law's own curve is `q (1 - q)` on `(0, 1]`. -/
theorem revenueCurve_unif {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (i : Fin 2) :
    revenueCurve (valueLaw dens lo hi i) q = q * (1 - q) := by
  rw [revenueCurve_valueLaw_eq dens lo hi i (hab i) (hfc i) (hfpos i) (hf1 i)
    uniform_isDensityRevenueCurve hq]
  simp [uniformRevenueCurve]

noncomputable def alloc (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := if 1 / 2 ≤ t i then 1 / 2 else 0
noncomputable def pay (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := 1 / 2 * alloc t i
noncomputable abbrev μ : Measure (Fin 2 → ℝ) := Measure.pi (valueLaw dens lo hi)

instance (i : Fin 2) : IsProbabilityMeasure (valueLaw dens lo hi i) :=
  isProbabilityMeasure_valueLaw (hab i) (hfc i) (hfpos i) (hf1 i)

theorem hpm : ∀ i, Measurable fun t => alloc t i := fun i =>
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const
    measurable_const

theorem hp : ∀ t i, alloc t i ∈ Icc (0 : ℝ) 1 := fun t i => by
  unfold alloc
  split_ifs <;> constructor <;> norm_num

theorem hfeas : ∀ t, ∑ i, alloc t i ≤ 1 := fun t => by
  rw [Fin.sum_univ_two]
  unfold alloc
  split_ifs <;> norm_num

theorem hx : ∀ i, Integrable (fun t => pay t i) μ := fun i =>
  Integrable.of_bound ((measurable_const.mul (hpm i)).aestronglyMeasurable) (1 / 4)
    (Filter.Eventually.of_forall fun t => by
      unfold pay alloc
      split_ifs <;> norm_num)

theorem interimAlloc_eq (i : Fin 2) (s : ℝ) :
    interimAlloc μ alloc i s = if 1 / 2 ≤ s then 1 / 2 else 0 := by
  simp [interimAlloc, alloc, Function.update_self]

theorem interimPayment_eq (i : Fin 2) (s : ℝ) :
    interimPayment μ pay i s = 1 / 2 * (if 1 / 2 ≤ s then 1 / 2 else 0) := by
  simp [interimPayment, pay, alloc, Function.update_self]

theorem hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc μ alloc i) (interimPayment μ pay i)
    (lo i) (hi i) := fun i s _ t _ => by
  simp only [truthfulUtility, interimAlloc_eq, interimPayment_eq]
  split_ifs <;> nlinarith

theorem hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc μ alloc i) (interimPayment μ pay i)
    (lo i) := fun i => by
  simp only [truthfulUtility, interimAlloc_eq, interimPayment_eq]
  norm_num

/-- The curve-free corollary on a real mechanism. -/
theorem revenue_le_four_mul_AP :
    ∫ t, ∑ i, pay t i ∂μ ≤ 4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular dens lo hi (fun _ => le_rfl)
    hab hfc hfpos hf1 hreg hpm hp hfeas hx hIC hIR

/-- Report slices of the payments are integrable at every report. -/
theorem hslice : HasIntegrableReportSlices μ pay (fun i => Icc (lo i) (hi i)) :=
  hasIntegrableReportSlices_of_bounded (y := pay)
    (fun i => by unfold pay; exact measurable_const.mul (hpm i)) (C := 1 / 4)
    (fun t i => by
      unfold pay alloc
      split_ifs <;> norm_num [abs_of_nonneg])
    _

/-- The faithful curve-free corollary on a real mechanism. -/
theorem revenue_le_four_mul_AP_of_slices :
    ∫ t, ∑ i, pay t i ∂μ ≤ 4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_of_slices dens lo hi
    (fun _ => le_rfl) hab hfc hfpos hf1 hreg hpm hp hfeas hx hslice hIC hIR

/-! ### The same client through the carrier theorem

`integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support` takes raw
regularity of the law, a full-measure carrier and participation on all of it. With the carrier
`[0, 1]`, participation at every type follows from participation at the lowest type `0` and
incentive compatibility. A larger carrier is legal too, but `[0, 2]` would ask incentive
compatibility at types the law never draws; a smaller one, `[1/2, 1]`, is not of full measure. -/

/-- Participation on the whole carrier, from the lowest type. -/
theorem hIR_Icc : ∀ i, ∀ t ∈ Icc (lo i) (hi i), 0 ≤
    truthfulUtility (interimAlloc μ alloc i) (interimPayment μ pay i) t := fun i _ ht =>
  (hIC i).utility_nonneg_of_lowest
    (fun s _ => (ExAnteRelaxation.interimAlloc_mem_Icc (valueLaw dens lo hi) hpm hp i s).1)
    (hIR i) ht

/-- The carrier theorem on the same mechanism, carriers `[0, 1]`. -/
theorem revenue_le_four_mul_AP_support :
    ∫ t, ∑ i, pay t i ∂μ ≤ 4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support (valueLaw dens lo hi)
    (fun i => ExAnteRelaxation.valueLaw_Iio_zero dens lo hi i le_rfl) hreg
    (S := fun i => Icc (lo i) (hi i))
    (fun i => UnitDemandPricing.RegularValues.valueLaw_compl_Icc i) hpm hp hfeas hx
    (fun i => hIC i) hIR_Icc

-- Carrier control: `[1/2, 1]` misses probability `1/2` of the uniform law, so the carrier
-- hypothesis fails.
example : valueLaw dens lo hi 0 (Icc (1 / 2 : ℝ) 1)ᶜ ≠ 0 := by
  intro h
  have hle : valueLaw dens lo hi 0 (Ico 0 (1 / 2)) ≤ valueLaw dens lo hi 0 (Icc (1 / 2 : ℝ) 1)ᶜ :=
    measure_mono fun t ht => fun h' => absurd h'.1 (not_le.2 ht.2)
  rw [h, nonpos_iff_eq_zero] at hle
  refine absurd hle ?_
  simp only [valueLaw, dens, lo, hi]
  have hsub : Ico (0 : ℝ) (1 / 2) ∩ Icc 0 1 = Ico 0 (1 / 2) :=
    inter_eq_left.2 fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico, hsub]
  simp

/-- The density-regularity corollary on the same mechanism. -/
theorem revenue_le_four_mul_AP_of_isRegularDensity :
    ∫ t, ∑ i, pay t i ∂μ ≤ 4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegularDensity dens lo hi
    (fun _ => le_rfl) hab hfc hfpos hf1 (fun _ => uniform_isRegularDensity) hpm hp hfeas hx hIC
    hIR

-- The law's own curve at the median quantile is `1/4`; wrong-value control `≠ 1/2`.
example : revenueCurve (valueLaw dens lo hi 0) (1 / 2) = 1 / 4 ∧
    revenueCurve (valueLaw dens lo hi 0) (1 / 2) ≠ 1 / 2 := by
  rw [revenueCurve_unif ⟨by norm_num, by norm_num⟩ 0]
  norm_num

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_of_slices

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundRegular.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundRegular.revenue_le_four_mul_AP_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_le_four_mul_AP_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing_of_isRegularDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousPricing_of_isRegularDensity

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isRegular_valueLaw_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isRegular_valueLaw_iff

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundRegular.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundRegular.revenue_le_four_mul_AP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_le_four_mul_AP

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundRegular
