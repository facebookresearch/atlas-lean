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
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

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
open Filter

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

/-! ### Density formulation: a wrong curve is rejected -/

-- `q ↦ q` is not a density revenue curve of the uniform law: at the price `1/2` the sale
-- probability is `1/2` and the receipt `1/4`, not `1/2`.
example : ¬ IsDensityRevenueCurve (dens 0) (lo 0) (hi 0) (fun q => q) := by
  intro h
  have := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [survival_unif] at this
  norm_num at this

-- Wrong-value controls for the client above.
example : ∫ t, ∑ i, pay t i ∂μ ≠ 1 / 2 := by rw [revenue_eq]; norm_num

example : sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) ≠ 1 / 4 := by
  rw [AP_sup]
  intro h
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < 3 * Real.sqrt 3 := by positivity
  rw [div_eq_iff hpos.ne'] at h
  nlinarith

/-! ### Incentives only on the support `[1, 2]`, and the lowest-type participation constraint

One bidder with value uniform on `[1, 2]`. Selling the item at price `1` to every report is
incentive compatible on `[1, 2]` with utility `0` at the lowest type `1`, and earns `1`; every
nonnegative common price earns at most `1`. The theorem applies. The all-reports theorem of
`AnonymousPricingOptimalBoundGeneral` does not: at the report-and-type `0` the utility is
`-1`. Selling at price `5` instead keeps incentive compatibility on `[1, 2]` and every other
hypothesis except participation at the lowest type, and earns `5 > 4 · 1`: the participation
constraint cannot be dropped. -/

noncomputable abbrev dens₁ : Fin 1 → ℝ → ℝ := fun _ _ => 1
abbrev lo₁ : Fin 1 → ℝ := fun _ => 1
abbrev hi₁ : Fin 1 → ℝ := fun _ => 2

theorem hab₁ : ∀ i : Fin 1, lo₁ i < hi₁ i := fun _ => one_lt_two
theorem hfc₁ : ∀ i, ContinuousOn (dens₁ i) (Icc (lo₁ i) (hi₁ i)) := fun _ => continuousOn_const
theorem hfpos₁ : ∀ i, ∀ t ∈ Icc (lo₁ i) (hi₁ i), 0 < dens₁ i t := fun _ _ _ => one_pos
theorem hf1₁ : ∀ i, ∫ t in lo₁ i..hi₁ i, dens₁ i t = 1 := fun _ => by norm_num

instance (i : Fin 1) : IsProbabilityMeasure (valueLaw dens₁ lo₁ hi₁ i) :=
  isProbabilityMeasure_valueLaw (hab₁ i) (hfc₁ i) (hfpos₁ i) (hf1₁ i)

noncomputable abbrev μ₁ : Measure (Fin 1 → ℝ) := Measure.pi (valueLaw dens₁ lo₁ hi₁)

theorem survival₁ (v : ℝ) : survival (dens₁ 0) (lo₁ 0) v = 2 - v := by
  simp [survival]; ring

/-- The revenue curve `q (2 - q)` of the uniform law on `[1, 2]`. -/
noncomputable abbrev curve₁ : Fin 1 → ℝ → ℝ := fun _ q => q * (2 - q)

theorem hRc₁ : ∀ i, IsDensityRevenueCurve (dens₁ i) (lo₁ i) (hi₁ i) (curve₁ i) :=
    fun i v _ => by
  change survival (dens₁ 0) (lo₁ 0) v * (2 - survival (dens₁ 0) (lo₁ 0) v) =
    v * survival (dens₁ 0) (lo₁ 0) v
  rw [survival₁]
  ring

theorem hR₁ : ∀ i, ConcaveOn ℝ (Icc 0 1) (curve₁ i) := fun _ => by
  refine ⟨convex_Icc 0 1, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have ht' : t = 1 - s := by linarith
  subst ht'
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]

/-- Every nonnegative common price earns at most `1` against the uniform law on `[1, 2]`. -/
theorem receipt_le_one₁ (r : ℝ) (hr : 0 ≤ r) : ∫ v, anonymousReceipt r v ∂μ₁ ≤ 1 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, real_Iio_eq_one_sub_acceptProb,
    sub_sub_cancel]
  have hacc1 : acceptProb (valueLaw dens₁ lo₁ hi₁ 0) r ≤ 1 := measureReal_le_one
  have hacc0 : 0 ≤ acceptProb (valueLaw dens₁ lo₁ hi₁ 0) r := measureReal_nonneg
  rcases le_or_gt r 1 with h1 | h1
  · nlinarith
  rcases le_or_gt r 2 with h2 | h2
  · rw [acceptProb, valueLaw_real_Ici dens₁ lo₁ hi₁ 0 ⟨h1.le, h2⟩ (hfc₁ 0) (hfpos₁ 0) (hf1₁ 0),
      survival₁]
    nlinarith [sq_nonneg (r - 1)]
  · rw [acceptProb, valueLaw_real_Ici_of_lt dens₁ lo₁ hi₁ 0 h2, mul_zero]
    norm_num

/-- Allocate the item to every report and charge `c`. -/
noncomputable def allocC (_ : Fin 1 → ℝ) (_ : Fin 1) : ℝ := 1
noncomputable def payC (c : ℝ) (_ : Fin 1 → ℝ) (_ : Fin 1) : ℝ := c

theorem interimAllocC (i : Fin 1) (s : ℝ) : interimAlloc μ₁ allocC i s = 1 := by
  simp [interimAlloc, allocC]

theorem interimPaymentC (c : ℝ) (i : Fin 1) (s : ℝ) : interimPayment μ₁ (payC c) i s = c := by
  simp [interimPayment, payC]

theorem hICC (c : ℝ) : ∀ i, IsIncentiveCompatibleOn (interimAlloc μ₁ allocC i)
    (interimPayment μ₁ (payC c) i) (lo₁ i) (hi₁ i) := fun i s _ t _ => by
  simp only [truthfulUtility, interimAllocC, interimPaymentC, le_refl]

theorem revenueC (c : ℝ) : ∫ t, ∑ i, payC c t i ∂μ₁ = c := by simp [payC]

theorem hxC (c : ℝ) : ∀ i, Integrable (fun t => payC c t i) μ₁ := fun _ => integrable_const c

-- The theorem on the price-`1` mechanism: revenue `1 ≤ 4 · 1`.
example : ∫ t, ∑ i, payC 1 t i ∂μ₁ ≤ 4 * 1 :=
  integral_sum_payment_le_four_mul_of_anonymous_le dens₁ lo₁ hi₁ (fun _ => zero_le_one) hab₁
    hfc₁ hfpos₁ hf1₁ (p := allocC) (x := payC 1) (fun _ => measurable_const)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (fun _ => by simp [allocC]) (hxC 1) (hICC 1)
    (fun i => by rw [truthfulUtility, interimAllocC, interimPaymentC]; norm_num) hRc₁ hR₁
    receipt_le_one₁

-- The all-reports participation hypothesis at type `0` fails for the same mechanism.
example : ¬ 0 ≤ truthfulUtility (interimAlloc μ₁ allocC 0) (interimPayment μ₁ (payC 1) 0) 0 := by
  simp [truthfulUtility, interimAllocC, interimPaymentC]

-- Participation at the lowest type cannot be dropped: price `5` keeps every other hypothesis,
-- violates it, and earns `5 > 4 · 1`.
example :
    IsIncentiveCompatibleOn (interimAlloc μ₁ allocC 0) (interimPayment μ₁ (payC 5) 0) 1 2 ∧
    ¬ 0 ≤ truthfulUtility (interimAlloc μ₁ allocC 0) (interimPayment μ₁ (payC 5) 0) 1 ∧
    (∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂μ₁ ≤ 1) ∧
    4 * 1 < ∫ t, ∑ i, payC 5 t i ∂μ₁ := by
  refine ⟨hICC 5 0, ?_, receipt_le_one₁, ?_⟩
  · simp only [truthfulUtility, interimAllocC, interimPaymentC]; norm_num
  · rw [revenueC]; norm_num

/-! ### Joint versus slice integrability

Two uniform bidders on `[0, 1]`. The payment `(t 1)⁻¹` charged only when the first report is
exactly `1/2` vanishes off a null event, so it is jointly integrable, but its slice at the legal
report `1/2` is `t ↦ (t 1)⁻¹`, which is not integrable on `[0, 1]`. Its interim payment at that
report is therefore the conventional `0`, and `HasIntegrableReportSlices` fails. So this
payment rule meets the joint-integrability hypothesis `hx` of the unsuffixed theorems but not the
slice hypothesis of the `…_of_slices` corollaries; its other hypotheses are not checked here. -/

noncomputable def payInv (t : Fin 2 → ℝ) (_ : Fin 2) : ℝ := if t 0 = 1 / 2 then (t 1)⁻¹ else 0

theorem measurable_payInv (i : Fin 2) : Measurable fun t => payInv t i :=
  Measurable.ite ((measurableSet_singleton _).preimage (measurable_pi_apply 0))
    (measurable_pi_apply 1).inv measurable_const

theorem integrable_payInv (i : Fin 2) : Integrable (fun t => payInv t i) μ := by
  refine (integrable_zero _ _ μ).congr ?_
  have hnull : μ {t | t 0 = 1 / 2} = 0 := by
    have hmp := measurePreserving_eval (valueLaw dens lo hi) 0
    have : {t : Fin 2 → ℝ | t 0 = 1 / 2} = Function.eval 0 ⁻¹' {1 / 2} := rfl
    rw [this, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet, valueLaw_eq,
      Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht
  have ht' : ¬ t 0 = 1 / 2 := ht
  change (0 : ℝ) = payInv t i
  simp only [payInv, ht', ↓reduceIte]

theorem not_integrable_slice_payInv :
    ¬ Integrable (fun t => payInv (Function.update t 0 (1 / 2)) 0) μ := by
  have hslice : (fun t : Fin 2 → ℝ => payInv (Function.update t 0 (1 / 2)) 0) =
      (fun y : ℝ => y⁻¹) ∘ Function.eval 1 := by
    funext t; simp [payInv]
  rw [hslice, (measurePreserving_eval (valueLaw dens lo hi) 1).integrable_comp
    measurable_inv.aestronglyMeasurable, valueLaw_eq]
  intro h
  have := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 h
  rw [intervalIntegrable_inv_iff] at this
  simp at this

example : (∀ i, Integrable (fun t => payInv t i) μ) ∧
    ¬ HasIntegrableReportSlices μ payInv (fun i => Icc (lo i) (hi i)) ∧
    interimPayment μ payInv 0 (1 / 2) = 0 := by
  refine ⟨integrable_payInv, fun h => not_integrable_slice_payInv
    (h 0 (1 / 2) ⟨by norm_num, by norm_num⟩), integral_undef not_integrable_slice_payInv⟩

/-! ### The benchmark over a compact price interval

Prices above every support point earn nothing, so restricting the common prices to `[0, 1]`
leaves the benchmark of the two uniform bidders unchanged. Prices restricted to `[0, 1/2]` miss
the optimal price `1/√3`; the example below checks only that the receipt `r (1 - r ^ 2)` at
`r = 1/2`, which is `3/8`, lies below the benchmark. -/

/-- The benchmark over prices in `[0, 1]` is the same `2 / (3 √3)`. -/
theorem AP_sup_Icc :
    sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Icc 0 1) = 2 / (3 * Real.sqrt 3) := by
  have hμ : μ = Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) := by
    change Measure.pi (valueLaw dens lo hi) = _
    congr 1
    funext i
    exact valueLaw_eq i
  rw [hμ]
  have hs : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.2 (by norm_num)
  have hmem : 1 / Real.sqrt 3 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).2 hs⟩
  exact IsGreatest.csSup_eq ⟨⟨1 / Real.sqrt 3, hmem, uniformTwo_anonymousRevenue_at_optimal_price⟩,
    fun y hy => uniformTwo_anonymousRevenue_isGreatest.2 (image_mono Icc_subset_Ici_self hy)⟩

-- Wrong-interval control: `3/8 < 2 / (3 √3)`.
example : (3 : ℝ) / 8 < 2 / (3 * Real.sqrt 3) := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt 3 - 16 / 9)]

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
