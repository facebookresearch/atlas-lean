/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBound
import MathlibExt.GameTheory.MechanismDesign.UniformTwoPostedPrice
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Client for `OPT ≤ 4 AP` with two independent uniform bidders on `[0, 1]`.

Every analytic and incentive hypothesis is discharged: densities, the revenue curve
`R q = q * (1 - q)` and its concavity, and an actual mechanism. The mechanism offers price `1/2`
to each bidder separately and, on acceptance, allocates with probability `1/2` (so at most one
unit is allocated in expectation per profile, `∑ p ≤ 1` ex post). Its interim rules are computed,
it is BIC on `[0, 1]` and IR at the lowest type, and its expected revenue is exactly `1/4`.

Every payment slice is integrable at every report (payments are measurable and bounded), so
the faithful corollary `integral_sum_payment_le_four_mul_anonymousPricing_of_slices` applies
as well as the joint-integrability statement. The composite gives `1/4 ≤ 4 · AP`. The value
of the benchmark, `AP = 2 / (3 √3)`, is taken from `uniformTwo_anonymousRevenue_isGreatest`
after identifying the density law with Lebesgue measure on `[0, 1]`. -/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (IsDensityRevenueCurve survival
  valueLaw_real_Ici valueLaw_real_Ici_of_lt)

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound

/-- Uniform density on `[0, 1]` for both bidders. -/
noncomputable abbrev dens : Fin 2 → ℝ → ℝ := fun _ _ => 1
abbrev lo : Fin 2 → ℝ := fun _ => 0
abbrev hi : Fin 2 → ℝ := fun _ => 1

theorem hab : ∀ i : Fin 2, lo i < hi i := fun _ => one_pos
theorem hfc : ∀ i, ContinuousOn (dens i) (Icc (lo i) (hi i)) := fun _ => continuousOn_const
theorem hfpos : ∀ i, ∀ t ∈ Icc (lo i) (hi i), 0 < dens i t := fun _ _ _ => one_pos
theorem hf1 : ∀ i, ∫ t in lo i..hi i, dens i t = 1 := fun _ => by simp

instance (i : Fin 2) : IsProbabilityMeasure (valueLaw dens lo hi i) :=
  isProbabilityMeasure_valueLaw (hab i) (hfc i) (hfpos i) (hf1 i)

/-- Survival of the uniform law: `1 - v`. -/
theorem survival_unif (v : ℝ) : survival (dens 0) (lo 0) v = 1 - v := by
  simp [survival]

/-- The revenue curve `q (1 - q)`. -/
noncomputable abbrev curve : Fin 2 → ℝ → ℝ := fun _ q => q * (1 - q)

theorem hRc : ∀ i, IsDensityRevenueCurve (dens i) (lo i) (hi i) (curve i) := fun i v _ => by
  change survival (dens 0) (lo 0) v * (1 - survival (dens 0) (lo 0) v) =
    v * survival (dens 0) (lo 0) v
  rw [survival_unif]
  ring

theorem hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (curve i) := fun _ => by
  refine ⟨convex_Icc 0 1, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have ht' : t = 1 - s := by linarith
  subst ht'
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]

/-! ### The mechanism -/

/-- Allocation: probability `1/2` to each bidder whose value is at least `1/2`. -/
noncomputable def alloc (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := if 1 / 2 ≤ t i then 1 / 2 else 0

/-- Payment: price `1/2` times the allocation probability. -/
noncomputable def pay (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := 1 / 2 * alloc t i

noncomputable abbrev μ : Measure (Fin 2 → ℝ) := Measure.pi (valueLaw dens lo hi)

theorem hpm : ∀ i, Measurable fun t => alloc t i := fun i =>
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const
    measurable_const

theorem hp : ∀ t i, alloc t i ∈ Icc (0 : ℝ) 1 := fun t i => by
  unfold alloc
  split_ifs <;> constructor <;> norm_num

theorem hfeas : ∀ t, ∑ i, alloc t i ≤ 1 := fun t => by
  rw [Fin.sum_univ_two]
  have h0 := (hp t 0).2
  have h1 := (hp t 1).2
  unfold alloc at *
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
  split_ifs with h1 h2 h2 <;> nlinarith

theorem hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc μ alloc i) (interimPayment μ pay i)
    (lo i) := fun i => by
  simp only [truthfulUtility, interimAlloc_eq, interimPayment_eq]
  norm_num

/-- **The composite on a real mechanism:** its expected revenue is at most `4 · AP`. -/
theorem revenue_le_four_mul_AP :
    ∫ t, ∑ i, pay t i ∂μ ≤ 4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing dens lo hi (fun _ => le_rfl) hab hfc
    hfpos hf1 hpm hp hfeas hx hIC hIR hRc hR

/-- The mechanism's expected revenue is exactly `1/4`. -/
theorem revenue_eq : ∫ t, ∑ i, pay t i ∂μ = 1 / 4 := by
  rw [integral_finsetSum _ (fun i _ => hx i)]
  have hi : ∀ i : Fin 2, ∫ t, pay t i ∂μ = 1 / 8 := fun i => by
    have : (fun t : Fin 2 → ℝ => pay t i) =
        fun t => (Ici (1 / 2 : ℝ)).indicator (fun _ => (1 / 4 : ℝ)) (t i) := by
      funext t
      simp only [pay, alloc, indicator, mem_Ici]
      split_ifs <;> norm_num
    rw [this, integral_comp_eval (μ := valueLaw dens lo hi)
      ((measurable_const.indicator measurableSet_Ici).aestronglyMeasurable),
      integral_indicator_const _ measurableSet_Ici, smul_eq_mul,
      valueLaw_real_Ici dens lo hi i ⟨by norm_num, by norm_num⟩ (hfc i) (hfpos i) (hf1 i)]
    change survival (dens 0) (lo 0) (1 / 2) * (1 / 4) = 1 / 8
    rw [survival_unif]
    norm_num
  simp [hi]
  norm_num

/-- Report slices of the payments are integrable at every report. -/
theorem hslice : HasIntegrableReportSlices μ pay (fun i => Icc (lo i) (hi i)) :=
  hasIntegrableReportSlices_of_bounded (y := pay)
    (fun i => by unfold pay; exact measurable_const.mul (hpm i)) (C := 1 / 4)
    (fun t i => by
      unfold pay alloc
      split_ifs <;> norm_num [abs_of_nonneg])
    _

/-- The faithful corollary on the same mechanism. -/
theorem revenue_le_four_mul_AP_of_slices :
    ∫ t, ∑ i, pay t i ∂μ ≤ 4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_slices dens lo hi (fun _ => le_rfl) hab
    hfc hfpos hf1 hpm hp hfeas hx hslice hIC hIR hRc hR

/-! ### The anonymous-pricing benchmark -/

/-- The density law is Lebesgue measure on `[0, 1]`. -/
theorem valueLaw_eq (i : Fin 2) : valueLaw dens lo hi i = volume.restrict (Icc (0 : ℝ) 1) := by
  simp [valueLaw, dens, lo, hi]

/-- The benchmark is `2 / (3 √3)`, attained at the price `1 / √3`. -/
theorem AP_sup :
    sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) = 2 / (3 * Real.sqrt 3) := by
  have hμ : μ = Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) := by
    change Measure.pi (valueLaw dens lo hi) = _
    congr 1
    funext i
    exact valueLaw_eq i
  rw [hμ]
  exact uniformTwo_anonymousRevenue_isGreatest.csSup_eq

/-- The composite's conclusion on this instance, with numbers: `1/4 ≤ 4 · 2 / (3 √3)`. -/
example : (1 : ℝ) / 4 ≤ 4 * (2 / (3 * Real.sqrt 3)) := by
  have h := revenue_le_four_mul_AP_of_slices
  rw [revenue_eq, AP_sup] at h
  exact h

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousPricing

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_of_anonymous_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_of_anonymous_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.bddAbove_expectedAnonymousRevenue_valueLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bddAbove_expectedAnonymousRevenue_valueLaw

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound.revenue_le_four_mul_AP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_le_four_mul_AP

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound.revenue_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_eq

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound.AP_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AP_sup

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound.revenue_le_four_mul_AP_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_le_four_mul_AP_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousPricing_of_slices

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBound
