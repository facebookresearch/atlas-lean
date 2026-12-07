/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.VirtualSurplusBound
import all MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for the multi-buyer revenue bound.

**Heterogeneous buyers.** Buyer `0` has the equal-revenue law (value `1 / U`, no finite mean,
curve `R(q) = 1` on `(0, 1]`, right limit `1` despite `R(0) = 0`, virtual value `0` almost surely);
buyer `1` has value `1/2` for sure, with right limit `0`.
The mechanism offers buyer `0` price `4`
and buyer `1` price `1/2`, each with allocation probability `1/2` on acceptance. Its revenue is
`3/4`; the bound is `1 + 1/2`. Negative control: without the endpoint terms the right side is
`1/2 < 3/4`, so the endpoint term cannot be dropped.

**Irregular control.** For a two-point law the curve is not concave, its right limit at `0` is
`0`, but `limitAtZero`, defined from the right slopes, is `-1`. A posted price that is incentive
compatible and individually rational then exceeds the formal right side, while the right side with
the true limit is attained. -/

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope quantileLaw)

namespace MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound

-- Reuse the single-buyer fixture: the same law governs both the mean and the report slices.
open MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound
  (pareto pareto_apply pareto_Iio_zero acceptProb_pareto isRegular_pareto
    rightSlope_pareto limitAtZero_pareto not_integrable_id_pareto revenueCurve_pareto)

-- The raw curve is constant on `(0, 1]`, the domain of raw regularity. Its assigned
-- value at zero is not its right limit.
example : revenueCurve pareto 0 = 0 ∧ revenueCurve pareto (1 / 2) = 1 ∧
    limitAtZero (revenueCurve pareto) = 1 := by
  exact ⟨by simp [revenueCurve], revenueCurve_pareto ⟨by norm_num, by norm_num⟩, limitAtZero_pareto⟩


/-! ### Point masses -/

theorem acceptProb_dirac (c p : ℝ) :
    acceptProb (Measure.dirac c) p = if p ≤ c then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : p ≤ c <;> simp [h, Set.indicator]

theorem dirac_Iio_zero {c : ℝ} (hc : 0 ≤ c) : Measure.dirac c (Iio 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp [Set.indicator, not_lt.2 hc]

theorem quantilePrice_dirac (c : ℝ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (Measure.dirac c) q = c := by
  have hset : {v | q ≤ acceptProb (Measure.dirac c) v} = Iic c := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_dirac]
    by_cases h : v ≤ c
    · simp [h, hq.2]
    · simp only [h, iff_false, ite_false, not_le]
      exact hq.1
  rw [quantilePrice, hset, csSup_Iic]

theorem revenueCurve_dirac (c : ℝ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    revenueCurve (Measure.dirac c) q = c * q := by
  rw [revenueCurve, quantilePrice_dirac c hq, mul_comm]

theorem isRegular_dirac (c : ℝ) : IsRegular (Measure.dirac c) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  rw [revenueCurve_dirac c hx, revenueCurve_dirac c hy, revenueCurve_dirac c hz]
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

theorem rightSlope_dirac (c : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    rightSlope (revenueCurve (Measure.dirac c)) q = c := by
  have hev : revenueCurve (Measure.dirac c) =ᶠ[𝓝[Ioi q] q] fun x => c * x := by
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact revenueCurve_dirac c ⟨hq.1.trans hx.1, hx.2.le⟩
  have hd : HasDerivWithinAt (revenueCurve (Measure.dirac c)) c (Ioi q) q := by
    have h1 : HasDerivWithinAt (fun x : ℝ => c * x) c (Ioi q) q := by
      simpa using (hasDerivWithinAt_id q (Ioi q)).const_mul c
    exact h1.congr_of_eventuallyEq hev (revenueCurve_dirac c ⟨hq.1, hq.2.le⟩)
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi q)

theorem limitAtZero_dirac (c : ℝ) : limitAtZero (revenueCurve (Measure.dirac c)) = 0 := by
  have hint : ∫ q in (0 : ℝ)..(1 / 2), rightSlope (revenueCurve (Measure.dirac c)) q =
      c / 2 := by
    have : ∫ q in (0 : ℝ)..(1 / 2), rightSlope (revenueCurve (Measure.dirac c)) q =
        ∫ q in (0 : ℝ)..(1 / 2), c := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 / 2 : ℝ))]
        with q hq12 hq
      rw [uIoc_of_le (by norm_num)] at hq
      exact rightSlope_dirac c ⟨hq.1, by linarith [lt_of_le_of_ne hq.2 hq12]⟩
    rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [limitAtZero, hint, revenueCurve_dirac c ⟨by norm_num, by norm_num⟩]; ring

/-! ### Mechanisms that read only the own value -/

section OwnValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Buyer `i` gets the item with probability `h i` when its value is at least `c i`. -/
noncomputable def ownAlloc (h c : ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  if c i ≤ v i then h i else 0

/-- It pays `c i` per unit. -/
noncomputable def ownPay (h c : ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ := c i * ownAlloc h c v i

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_ownAlloc (h c : ι → ℝ) (i : ι) : Measurable fun v => ownAlloc h c v i :=
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const
    measurable_const

variable {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

theorem interimAlloc_own (h c : ι → ℝ) (i : ι) (s : ℝ) :
    interimAlloc (Measure.pi ν) (ownAlloc h c) i s = if c i ≤ s then h i else 0 := by
  simp [interimAlloc, ownAlloc, Function.update_self]

theorem interimPayment_own (h c : ι → ℝ) (i : ι) (s : ℝ) :
    interimPayment (Measure.pi ν) (ownPay h c) i s = c i * (if c i ≤ s then h i else 0) := by
  simp [interimPayment, ownPay, ownAlloc, Function.update_self]

theorem ic_own {h c : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (i : ι) (t s : ℝ) :
    t * interimAlloc (Measure.pi ν) (ownAlloc h c) i s -
        interimPayment (Measure.pi ν) (ownPay h c) i s ≤
      truthfulUtility (interimAlloc (Measure.pi ν) (ownAlloc h c) i)
        (interimPayment (Measure.pi ν) (ownPay h c) i) t := by
  simp only [truthfulUtility, interimAlloc_own, interimPayment_own]
  have := hh i
  split_ifs <;> nlinarith

theorem ir_own {h c : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (i : ι) (t : ℝ) :
    0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) (ownAlloc h c) i)
        (interimPayment (Measure.pi ν) (ownPay h c) i) t := by
  simp only [truthfulUtility, interimAlloc_own, interimPayment_own]
  have := hh i
  split_ifs <;> nlinarith

omit [DecidableEq ι] in
theorem integrable_ownPay (h c : ι → ℝ) (i : ι) :
    Integrable (fun v => ownPay h c v i) (Measure.pi ν) :=
  Integrable.of_bound ((measurable_const.mul (measurable_ownAlloc h c i)).aestronglyMeasurable)
    (|c i| * |h i|) (ae_of_all _ fun v => by
      simp only [ownPay, ownAlloc, Real.norm_eq_abs, abs_mul]
      split_ifs
      · exact le_rfl
      · simp; positivity)

omit [DecidableEq ι] in
/-- The revenue: `∑ i, c i h i Pr[v_i ≥ c i]`. -/
theorem revenue_own (h c : ι → ℝ) :
    ∫ v, ∑ i, ownPay h c v i ∂(Measure.pi ν) = ∑ i, c i * h i * acceptProb (ν i) (c i) := by
  rw [integral_finsetSum _ fun i _ => integrable_ownPay h c i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : (fun v : ι → ℝ => ownPay h c v i) =
      fun v => (Ici (c i)).indicator (fun _ => c i * h i) (v i) := by
    funext v; simp [ownPay, ownAlloc, Set.indicator, mem_Ici]
  rw [hf, integral_comp_eval (μ := ν)
    ((measurable_const.indicator measurableSet_Ici).aestronglyMeasurable),
    integral_indicator_const _ measurableSet_Ici, smul_eq_mul, acceptProb, mul_comm]

end OwnValue

/-- Almost every quantile coordinate lies in `(0, 1)`. -/
theorem ae_coord_Ioo {ι : Type*} [Fintype ι] (i : ι) :
    ∀ᵐ u ∂(quantileProduct ι), u i ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ q ∂quantileLaw, q ∈ Ioo (0 : ℝ) 1 := by
    rw [quantileLaw, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with q hq1 hq
    exact ⟨hq.1, lt_of_le_of_ne hq.2 hq1⟩
  exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => quantileLaw) i).ae h


/-! ### Two heterogeneous buyers -/

noncomputable def laws : Fin 2 → Measure ℝ := ![pareto, Measure.dirac (1 / 2)]

instance (i : Fin 2) : IsProbabilityMeasure (laws i) := by
  fin_cases i <;> simp [laws] <;> infer_instance

noncomputable def heights : Fin 2 → ℝ := ![1 / 2, 1 / 2]
noncomputable def prices : Fin 2 → ℝ := ![4, 1 / 2]

theorem laws_Iio_zero (i : Fin 2) : laws i (Iio 0) = 0 := by
  fin_cases i
  · exact pareto_Iio_zero
  · exact dirac_Iio_zero (by norm_num)

theorem laws_isRegular (i : Fin 2) : IsRegular (laws i) := by
  fin_cases i
  · exact isRegular_pareto
  · exact isRegular_dirac _

theorem heights_nonneg (i : Fin 2) : 0 ≤ heights i := by fin_cases i <;> norm_num [heights]

theorem ownAlloc_mem (v : Fin 2 → ℝ) (i : Fin 2) :
    ownAlloc heights prices v i ∈ Icc (0 : ℝ) 1 := by
  unfold ownAlloc; fin_cases i <;> simp [heights] <;> split_ifs <;> norm_num

theorem ownAlloc_feasible (v : Fin 2 → ℝ) : ∑ i, ownAlloc heights prices v i ≤ 1 := by
  rw [Fin.sum_univ_two]; unfold ownAlloc; simp [heights]; split_ifs <;> norm_num

/-- Allocation slices need no hypothesis: `integrable_allocSlice` at `Measure.pi laws` gives the
slice at any report, here the report `5` of buyer `0`. -/
example : Integrable (fun t => ownAlloc heights prices (Function.update t 0 5) 0)
    (Measure.pi laws) :=
  integrable_allocSlice (μ := Measure.pi laws) (measurable_ownAlloc heights prices) ownAlloc_mem
    0 5

/-- The revenue is `3/4`. -/
theorem revenue_example :
    ∫ v, ∑ i, ownPay heights prices v i ∂(Measure.pi laws) = 3 / 4 := by
  rw [revenue_own, Fin.sum_univ_two]
  simp only [laws, prices, heights, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [acceptProb_pareto (by norm_num), acceptProb_dirac]
  norm_num

/-- The endpoint terms sum to `1`. -/
theorem endpoint_example : ∑ i, limitAtZero (revenueCurve (laws i)) = 1 := by
  rw [Fin.sum_univ_two]
  simp only [laws, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [limitAtZero_pareto, limitAtZero_dirac]; norm_num

/-- The expected positive virtual surplus is `1/2`. -/
theorem virtualSurplus_example :
    ∫ u, positiveMaxVirtual laws u ∂(quantileProduct (Fin 2)) = 1 / 2 := by
  have hae : ∀ᵐ u ∂(quantileProduct (Fin 2)), positiveMaxVirtual laws u = 1 / 2 := by
    filter_upwards [ae_coord_Ioo (0 : Fin 2), ae_coord_Ioo (1 : Fin 2)] with u h0 h1
    have v0 : MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.virtualSlope laws 0 (u 0) = 0 := by
      exact rightSlope_pareto h0
    have v1 : MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.virtualSlope laws 1 (u 1) = 1 / 2 := by
      exact rightSlope_dirac _ h1
    apply le_antisymm
    · refine (positiveMaxVirtual_le_iff (by norm_num)).2 fun i => ?_
      fin_cases i
      · simp only [Fin.zero_eta]; rw [v0]; norm_num
      · simp only [Fin.mk_one]; rw [v1]
    · have := le_positiveMaxVirtual (ν := laws) u 1
      rwa [v1] at this
  rw [integral_congr_ae hae]
  simp

/-- **The theorem on the example:** revenue `3/4` is at most `1 + 1/2`. -/
theorem bound_example :
    ∫ v, ∑ i, ownPay heights prices v i ∂(Measure.pi laws) ≤
      ∑ i, limitAtZero (revenueCurve (laws i)) +
        ∫ u, positiveMaxVirtual laws u ∂(quantileProduct (Fin 2)) :=
  integral_sum_payment_le_virtualSurplus laws_Iio_zero laws_isRegular
    (measurable_ownAlloc heights prices) ownAlloc_mem ownAlloc_feasible
    (integrable_ownPay heights prices)
    (fun i => ae_of_all _ fun t s _ => ic_own heights_nonneg i t s)
    (fun i => ae_of_all _ fun t => ir_own heights_nonneg i t)

example : (3 / 4 : ℝ) ≤ 1 + 1 / 2 := by
  have h := bound_example
  rwa [revenue_example, endpoint_example, virtualSurplus_example] at h

/-- **Negative control: the endpoint terms are needed.** The expected positive virtual surplus
alone, `1/2`, is below the revenue `3/4` of this incentive-compatible mechanism. -/
theorem endpoint_needed :
    ¬ (∫ v, ∑ i, ownPay heights prices v i ∂(Measure.pi laws) ≤
      ∫ u, positiveMaxVirtual laws u ∂(quantileProduct (Fin 2))) := by
  rw [revenue_example, virtualSurplus_example]; norm_num

/-- The distribution-function form on the example: the tail integral is `1/2` as well. -/
example : ∫ z in Ioi 0, (1 - ∏ i, (MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw
    (revenueCurve (laws i))).real (Iic z)) = 1 / 2 := by
  rw [← integral_positiveMaxVirtual_eq laws_Iio_zero laws_isRegular, virtualSurplus_example]



/-! ### Slice integrability

`mixPay` charges buyer `1` only when buyer `0`'s value is at least `2`: its report slices depend on
the other buyer's value, yet every slice at every report is integrable and the interim payments
equal those of `ownPay`, so the slice form of the theorem applies with actual expectations. The
control `slices_control` has a jointly integrable payment whose slice at the legal report `5` is
not integrable; the interim payment there is the totalized value `0`. -/

/-- Buyer `1` pays `1/2` per unit only when buyer `0`'s value is at least `2`. -/
noncomputable def mixPay (v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 1 then (if 1 / 2 ≤ v 1 then 1 / 2 else 0) * (if 2 ≤ v 0 then 1 else 0)
  else ownPay heights prices v i

theorem measurable_mixPay (i : Fin 2) : Measurable fun v => mixPay v i := by
  unfold mixPay ownPay ownAlloc
  split_ifs
  · exact (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 1))
      measurable_const measurable_const).mul (Measurable.ite (measurableSet_le measurable_const
      (measurable_pi_apply 0)) measurable_const measurable_const)
  · exact measurable_const.mul (Measurable.ite (measurableSet_le measurable_const
      (measurable_pi_apply i)) measurable_const measurable_const)

theorem abs_mixPay_le (v : Fin 2 → ℝ) (i : Fin 2) : |mixPay v i| ≤ 2 := by
  unfold mixPay ownPay ownAlloc
  fin_cases i <;> simp [heights, prices] <;> split_ifs <;> norm_num

theorem integrable_mixPay_slice (i : Fin 2) (s : ℝ) :
    Integrable (fun t => mixPay (Function.update t i s) i) (Measure.pi laws) :=
  Integrable.of_bound ((measurable_mixPay i).comp (measurable_update' (a := i) |>.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable 2
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_mixPay_le _ i)

theorem integrable_mixPay (i : Fin 2) : Integrable (fun t => mixPay t i) (Measure.pi laws) :=
  Integrable.of_bound (measurable_mixPay i).aestronglyMeasurable 2
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_mixPay_le _ i)

/-- The slices of `mixPay` are not constant: at report `1`, buyer `1` pays `1/2` or `0` according
to buyer `0`'s value. -/
theorem mixPay_slice_nonconstant :
    mixPay (Function.update ![3, 0] 1 1) 1 = 1 / 2 ∧ mixPay (Function.update ![1, 0] 1 1) 1 = 0 := by
  constructor <;> norm_num [mixPay, Function.update]

theorem interimPayment_mixPay :
    interimPayment (Measure.pi laws) mixPay = interimPayment (Measure.pi laws)
      (ownPay heights prices) := by
  funext i s
  fin_cases i
  · simp [interimPayment, mixPay]
  · have hf : (fun t : Fin 2 → ℝ => mixPay (Function.update t 1 s) 1) =
        fun t => (if 1 / 2 ≤ s then 1 / 2 else 0) * (Ici (2 : ℝ)).indicator 1 (t 0) := by
      funext t
      simp [mixPay, Function.update, Set.indicator, mem_Ici]
    have hp : (pareto).real (Ici 2) = 1 / 2 := by
      have := acceptProb_pareto (show (1 : ℝ) ≤ 2 by norm_num)
      rw [acceptProb] at this; rw [this]
    simp only [Fin.mk_one, interimPayment]
    rw [hf, integral_const_mul, integral_comp_eval (μ := laws)
      ((measurable_one.indicator measurableSet_Ici).aestronglyMeasurable),
      integral_indicator_one measurableSet_Ici]
    rw [show laws 0 = pareto from rfl, hp]
    simp [ownPay, ownAlloc, prices, heights]

/-- **The slice form on actual expectations.** Every payment slice at every report is integrable
and buyer `1`'s slices vary with buyer `0`'s value. -/
theorem bound_example_of_slices :
    ∫ v, ∑ i, mixPay v i ∂(Measure.pi laws) ≤
      ∑ i, limitAtZero (revenueCurve (laws i)) +
        ∫ x in Ioi 0, (1 - ∏ i, (MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw
          (revenueCurve (laws i))).real (Iic x)) :=
  integral_sum_payment_le_virtualCDF_of_slices laws_Iio_zero laws_isRegular
    (measurable_ownAlloc heights prices) ownAlloc_mem ownAlloc_feasible integrable_mixPay
    (fun i s _ => integrable_mixPay_slice i s)
    (fun i => ae_of_all _ fun t s _ => by
      rw [interimPayment_mixPay]; exact ic_own heights_nonneg i t s)
    (fun i => ae_of_all _ fun t => by rw [interimPayment_mixPay]; exact ir_own heights_nonneg i t)

/-- `mixPay` earns the same `3/4`. -/
theorem revenue_mixPay : ∫ v, ∑ i, mixPay v i ∂(Measure.pi laws) = 3 / 4 := by
  rw [← revenue_example, integral_finsetSum _ fun i _ => integrable_mixPay i,
    integral_finsetSum _ fun i _ => integrable_ownPay heights prices i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_eq_integral_integral_update
      laws i (integrable_mixPay i),
    integral_eq_integral_integral_update
      laws i (integrable_ownPay heights prices i)]
  have := congrFun (congrFun interimPayment_mixPay i)
  simp only [interimPayment] at this
  simp only [this]

/-- Two equal-revenue buyers. -/
noncomputable def paretoPair : Fin 2 → Measure ℝ := fun _ => pareto

instance (i : Fin 2) : IsProbabilityMeasure (paretoPair i) := by
  unfold paretoPair; infer_instance

/-- A payment rule that is `0` except at the report `5` of buyer `0`, where buyer `0` pays buyer
`1`'s value. Report `5` is in the Pareto support but has zero singleton probability. -/
noncomputable def offSupportPay (v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 ∧ v 0 = 5 then v 1 else 0

/-- **Control: joint integrability does not give slice integrability.** The payment is jointly
integrable (it vanishes almost surely, since `{5}` has probability zero), but its slice at the
legal report `5` is buyer `1`'s value, which has no finite mean; the totalized interim payment at
`5` is `0`. -/
theorem slices_control :
    Integrable (fun t => offSupportPay t 0) (Measure.pi paretoPair) ∧
      ¬ Integrable (fun t => offSupportPay (Function.update t 0 5) 0) (Measure.pi paretoPair) ∧
      interimPayment (Measure.pi paretoPair) offSupportPay 0 5 = 0 := by
  have h5 : pareto {5} = 0 := by
    rw [pareto_apply (measurableSet_singleton 5)]
    refine measure_mono_null (fun u hu => ?_) (measure_singleton (1 / 5 : ℝ))
    have h1 : 1 / u = 5 := hu.1
    have hu0 : u ≠ 0 := hu.2.1.ne'
    simp only [mem_singleton_iff]
    field_simp at h1 ⊢
    linarith
  have hae : (fun t : Fin 2 → ℝ => offSupportPay t 0) =ᵐ[Measure.pi paretoPair] 0 := by
    have hq := (Measure.quasiMeasurePreserving_eval paretoPair 0).ae
      (measure_eq_zero_iff_ae_notMem.1 h5)
    filter_upwards [hq] with t ht
    simp only [Function.eval, mem_singleton_iff] at ht
    simp [offSupportPay, ht]
  have hslice : (fun t : Fin 2 → ℝ => offSupportPay (Function.update t 0 5) 0) = fun t => t 1 := by
    funext t; simp [offSupportPay, Function.update]
  refine ⟨(integrable_congr hae).2 (integrable_zero _ _ _), ?_, ?_⟩
  · rw [hslice]
    intro h
    exact not_integrable_id_pareto
      (((measurePreserving_eval paretoPair 1).integrable_comp
        aestronglyMeasurable_id).1 h)
  · rw [interimPayment, hslice]
    exact integral_undef fun h => not_integrable_id_pareto
      (((measurePreserving_eval paretoPair 1).integrable_comp
        aestronglyMeasurable_id).1 h)

/-! ### Control: an irregular law

Value `0` with probability `3/4` and `4` with probability `1/4`. The raw curve is `4 q` on
`(0, 1/4]` and `0` on `(1/4, 1]`: not concave. Its right limit at `0` is `0`, but its right slope
is `4` then `0`, so `limitAtZero`, computed from the slope, is `-1`. The posted price `4` is
incentive compatible and individually rational, with revenue `1`. It equals the right side `0 + 1`
computed with the true limit and exceeds the formal right side `-1 + 1 = 0`. The control shows
that the formal statement needs regularity because `limitAtZero` is then the right limit, not that
every virtual-surplus inequality fails for this law. -/

noncomputable def twoAtom : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 4

instance : IsProbabilityMeasure twoAtom := ⟨by
  rw [twoAtom, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem twoAtom_apply {s : Set ℝ} (hs : MeasurableSet s) :
    twoAtom s = ENNReal.ofReal (3 / 4) * s.indicator 1 0 +
      ENNReal.ofReal (1 / 4) * s.indicator 1 4 := by
  rw [twoAtom, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

theorem twoAtom_Iio_zero : twoAtom (Iio 0) = 0 := by
  rw [twoAtom_apply measurableSet_Iio]
  simp [Set.indicator, show ¬ ((4 : ℝ) < 0) by norm_num]

theorem acceptProb_twoAtom (p : ℝ) :
    acceptProb twoAtom p = (if p ≤ 0 then 3 / 4 else 0) + (if p ≤ 4 then 1 / 4 else 0) := by
  rw [acceptProb, measureReal_def, twoAtom_apply measurableSet_Ici]
  by_cases h0 : p ≤ 0 <;> by_cases h4 : p ≤ 4
  · simp only [Set.indicator, mem_Ici, h0, h4, ite_true, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  · exact absurd (h0.trans (by norm_num)) h4
  · simp only [Set.indicator, mem_Ici, h0, h4, ite_true, ite_false, Pi.one_apply, mul_one,
      mul_zero, zero_add]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  · simp [Set.indicator, h0, h4]

theorem quantilePrice_twoAtom_low {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 4)) :
    quantilePrice twoAtom q = 4 := by
  have hset : {v | q ≤ acceptProb twoAtom v} = Iic 4 := by
    ext v
    change q ≤ acceptProb twoAtom v ↔ v ≤ 4
    rw [acceptProb_twoAtom]
    have := hq.1; have := hq.2
    split_ifs with h0 h4 h4 <;> constructor <;> intro h <;> linarith
  rw [quantilePrice, hset, csSup_Iic]

theorem quantilePrice_twoAtom_high {q : ℝ} (hq : q ∈ Ioc (1 / 4 : ℝ) 1) :
    quantilePrice twoAtom q = 0 := by
  have hset : {v | q ≤ acceptProb twoAtom v} = Iic 0 := by
    ext v
    change q ≤ acceptProb twoAtom v ↔ v ≤ 0
    rw [acceptProb_twoAtom]
    have := hq.1; have := hq.2
    split_ifs with h0 h4 h4 <;> constructor <;> intro h <;> linarith
  rw [quantilePrice, hset, csSup_Iic]

theorem revenueCurve_twoAtom_low {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 4)) :
    revenueCurve twoAtom q = 4 * q := by
  rw [revenueCurve, quantilePrice_twoAtom_low hq, mul_comm]

theorem revenueCurve_twoAtom_high {q : ℝ} (hq : q ∈ Ioc (1 / 4 : ℝ) 1) :
    revenueCurve twoAtom q = 0 := by
  rw [revenueCurve, quantilePrice_twoAtom_high hq, mul_zero]

theorem not_isRegular_twoAtom : ¬ IsRegular twoAtom := by
  intro h
  have hc := h.2 (show (1 / 4 : ℝ) ∈ Ioc 0 1 by norm_num) (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  have hpt : (2 / 3 : ℝ) • (1 / 4 : ℝ) + (1 / 3 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  rw [hpt] at hc
  simp only [smul_eq_mul] at hc
  rw [revenueCurve_twoAtom_low ⟨by norm_num, le_rfl⟩, revenueCurve_twoAtom_high
    ⟨by norm_num, le_rfl⟩, revenueCurve_twoAtom_high ⟨by norm_num, by norm_num⟩] at hc
  norm_num at hc

theorem rightSlope_twoAtom_low {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1 / 4)) :
    rightSlope (revenueCurve twoAtom) q = 4 := by
  have hev : revenueCurve twoAtom =ᶠ[𝓝[Ioi q] q] fun x => 4 * x := by
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact revenueCurve_twoAtom_low ⟨hq.1.trans hx.1, hx.2.le⟩
  have hd : HasDerivWithinAt (revenueCurve twoAtom) 4 (Ioi q) q := by
    have h1 : HasDerivWithinAt (fun x : ℝ => 4 * x) 4 (Ioi q) q := by
      simpa using (hasDerivWithinAt_id q (Ioi q)).const_mul (4 : ℝ)
    exact h1.congr_of_eventuallyEq hev (revenueCurve_twoAtom_low ⟨hq.1, hq.2.le⟩)
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi q)

theorem rightSlope_twoAtom_high {q : ℝ} (hq : q ∈ Ioo (1 / 4 : ℝ) 1) :
    rightSlope (revenueCurve twoAtom) q = 0 := by
  have hev : revenueCurve twoAtom =ᶠ[𝓝[Ioi q] q] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact revenueCurve_twoAtom_high ⟨hq.1.trans hx.1, hx.2.le⟩
  have hd : HasDerivWithinAt (revenueCurve twoAtom) 0 (Ioi q) q :=
    (hasDerivWithinAt_const q (Ioi q) (0 : ℝ)).congr_of_eventuallyEq hev
      (revenueCurve_twoAtom_high ⟨hq.1, hq.2.le⟩)
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi q)

/-- The right slope is `4 · 1[q < 1/4]` almost everywhere on `(0, 1]`. -/
theorem rightSlope_twoAtom_ae : ∀ᵐ q ∂quantileLaw,
    rightSlope (revenueCurve twoAtom) q = (Iio (1 / 4 : ℝ)).indicator (fun _ => 4) q := by
  rw [quantileLaw, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 / 4 : ℝ)),
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with q hq4 hq1 hq
  rcases lt_or_gt_of_ne (show q ≠ 1 / 4 from hq4) with h | h
  · rw [rightSlope_twoAtom_low ⟨hq.1, h⟩, Set.indicator_of_mem (show q ∈ Iio (1 / 4 : ℝ) from h)]
  · rw [rightSlope_twoAtom_high ⟨h, lt_of_le_of_ne hq.2 hq1⟩,
      Set.indicator_of_notMem (show q ∉ Iio (1 / 4 : ℝ) from not_lt.2 h.le)]

theorem setIntegral_indicator_quarter {b : ℝ} (hb : 1 / 4 ≤ b) :
    ∫ q in Ioc (0 : ℝ) b, (Iio (1 / 4 : ℝ)).indicator (fun _ => (4 : ℝ)) q = 1 := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    setIntegral_const, smul_eq_mul]
  have hset : Iio (1 / 4 : ℝ) ∩ Ioc 0 b = Ioo 0 (1 / 4) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [hset, Real.volume_real_Ioo_of_le (by norm_num)]; norm_num

theorem limitAtZero_twoAtom : limitAtZero (revenueCurve twoAtom) = -1 := by
  have hint : ∫ q in (0 : ℝ)..(1 / 2), rightSlope (revenueCurve twoAtom) q = 1 := by
    have h := rightSlope_twoAtom_ae
    rw [quantileLaw, ae_restrict_iff' measurableSet_Ioc] at h
    have hc : ∫ q in Ioc (0 : ℝ) (1 / 2), rightSlope (revenueCurve twoAtom) q =
        ∫ q in Ioc (0 : ℝ) (1 / 2), (Iio (1 / 4 : ℝ)).indicator (fun _ => (4 : ℝ)) q :=
      setIntegral_congr_ae measurableSet_Ioc (by
        filter_upwards [h] with q hq hq'
        exact hq ⟨hq'.1, by linarith [hq'.2]⟩)
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num), hc,
      setIntegral_indicator_quarter (by norm_num)]
  rw [limitAtZero, hint, revenueCurve_twoAtom_high ⟨by norm_num, by norm_num⟩]; norm_num

/-- The curve's actual right limit at `0` is `0`: it is `4 q` on `(0, 1/4]`. -/
theorem tendsto_revenueCurve_twoAtom : Tendsto (revenueCurve twoAtom) (𝓝[>] 0) (𝓝 0) := by
  have hlin : Tendsto (fun q : ℝ => 4 * q) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ => 4 * q) := continuous_const.mul continuous_id
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlin.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with q hq
  exact (revenueCurve_twoAtom_low ⟨hq.1, hq.2.le⟩).symm

/-- So the right limit `0` and the slope-defined `limitAtZero = -1` differ. -/
example : ¬ Tendsto (revenueCurve twoAtom) (𝓝[>] 0) (𝓝 (limitAtZero (revenueCurve twoAtom))) := by
  intro h
  have := tendsto_nhds_unique h tendsto_revenueCurve_twoAtom
  rw [limitAtZero_twoAtom] at this
  norm_num at this

noncomputable def onePrice : Fin 1 → ℝ := fun _ => 4
noncomputable def oneHeight : Fin 1 → ℝ := fun _ => 1

theorem revenue_twoAtom :
    ∫ v, ∑ i, ownPay oneHeight onePrice v i ∂(Measure.pi fun _ : Fin 1 => twoAtom) = 1 := by
  rw [revenue_own]
  simp only [Finset.univ_unique, Finset.sum_singleton, onePrice, oneHeight]
  rw [acceptProb_twoAtom]; norm_num

theorem virtualSurplus_twoAtom :
    ∫ u, positiveMaxVirtual (fun _ : Fin 1 => twoAtom) u ∂(quantileProduct (Fin 1)) = 1 := by
  have hpt : positiveMaxVirtual (fun _ : Fin 1 => twoAtom) =
      fun u => max (rightSlope (revenueCurve twoAtom) (u 0)) 0 := by
    funext u
    simp [positiveMaxVirtual, MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.virtualSlope,
      Finset.univ_unique, Real.coe_toNNReal']
  have hm : Measurable fun q : ℝ => max (rightSlope (revenueCurve twoAtom) q) 0 :=
    (measurable_derivWithin_Ioi _).max measurable_const
  rw [hpt, quantileProduct]
  rw [integral_comp_eval (μ := fun _ : Fin 1 => quantileLaw) (i := 0)
    (f := fun q : ℝ => max (rightSlope (revenueCurve twoAtom) q) 0) hm.aestronglyMeasurable,
    ← setIntegral_indicator_quarter (b := 1) (by norm_num)]
  refine integral_congr_ae ?_
  filter_upwards [rightSlope_twoAtom_ae] with q hq
  rw [hq]
  by_cases h : q < 1 / 4
  · rw [Set.indicator_of_mem (show q ∈ Iio (1 / 4 : ℝ) from h)]; norm_num
  · rw [Set.indicator_of_notMem (show q ∉ Iio (1 / 4 : ℝ) from h)]; simp

/-- **Control: `limitAtZero` is the right limit only under regularity.** The law is not regular.
The posted price `4` is incentive compatible against every report and individually rational at
every type. The curve's right limit at `0` is `0`, while the slope-defined `limitAtZero` is `-1`.
With the true limit the right side `0 + 1` equals the revenue `1`; the formal right side
`-1 + 1 = 0` is below it, so the stated bound fails without `IsRegular`. -/
theorem irregular_limitAtZero_control : ¬ IsRegular twoAtom ∧
    (∀ t s : ℝ, t * interimAlloc (Measure.pi fun _ : Fin 1 => twoAtom) (ownAlloc oneHeight onePrice)
        0 s - interimPayment (Measure.pi fun _ : Fin 1 => twoAtom) (ownPay oneHeight onePrice) 0 s ≤
      truthfulUtility (interimAlloc (Measure.pi fun _ : Fin 1 => twoAtom)
        (ownAlloc oneHeight onePrice) 0)
        (interimPayment (Measure.pi fun _ : Fin 1 => twoAtom) (ownPay oneHeight onePrice) 0) t) ∧
    (∀ t : ℝ, 0 ≤ truthfulUtility (interimAlloc (Measure.pi fun _ : Fin 1 => twoAtom)
        (ownAlloc oneHeight onePrice) 0)
        (interimPayment (Measure.pi fun _ : Fin 1 => twoAtom) (ownPay oneHeight onePrice) 0) t) ∧
    Tendsto (revenueCurve twoAtom) (𝓝[>] 0) (𝓝 0) ∧
    limitAtZero (revenueCurve twoAtom) = -1 ∧
    ∫ v, ∑ i, ownPay oneHeight onePrice v i ∂(Measure.pi fun _ : Fin 1 => twoAtom) =
      0 + ∫ u, positiveMaxVirtual (fun _ : Fin 1 => twoAtom) u ∂(quantileProduct (Fin 1)) ∧
    ¬ (∫ v, ∑ i, ownPay oneHeight onePrice v i ∂(Measure.pi fun _ : Fin 1 => twoAtom) ≤
      ∑ i : Fin 1, limitAtZero (revenueCurve ((fun _ : Fin 1 => twoAtom) i)) +
        ∫ u, positiveMaxVirtual (fun _ : Fin 1 => twoAtom) u ∂(quantileProduct (Fin 1))) := by
  refine ⟨not_isRegular_twoAtom, fun t s => ic_own (fun _ => zero_le_one) 0 t s,
    fun t => ir_own (fun _ => zero_le_one) 0 t, tendsto_revenueCurve_twoAtom, limitAtZero_twoAtom,
    ?_, ?_⟩
  · rw [revenue_twoAtom, virtualSurplus_twoAtom]; norm_num
  · rw [revenue_twoAtom, virtualSurplus_twoAtom]
    simp only [Finset.univ_unique, Finset.sum_singleton, limitAtZero_twoAtom]
    norm_num

/-! ### Closed and strict distribution functions

On the two-buyer example the virtual values are `0` and `1/2` at almost every quantile, so the
virtual laws are the point masses at `0` and `1/2`. At `x = 1/2` the integrand with closed
distribution functions is `1 - 1 · 1 = 0` and the one with strict distribution functions is
`1 - 1 · 0 = 1`; `integral_one_sub_prod_virtualCDF_strict` says that the integrals over
`(0, ∞)` agree all the same. -/

theorem virtualLaw_laws_zero : MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw
    (revenueCurve (laws 0)) = Measure.dirac 0 := by
  have hae : rightSlope (revenueCurve (laws 0)) =ᵐ[quantileLaw] fun _ => (0 : ℝ) := by
    rw [EventuallyEq, quantileLaw, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with q hq1 hq
    exact rightSlope_pareto ⟨hq.1, lt_of_le_of_ne hq.2 hq1⟩
  rw [MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw, Measure.map_congr hae,
    Measure.map_const, measure_univ, one_smul]

theorem virtualLaw_laws_one : MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw
    (revenueCurve (laws 1)) = Measure.dirac (1 / 2) := by
  have hae : rightSlope (revenueCurve (laws 1)) =ᵐ[quantileLaw] fun _ => (1 / 2 : ℝ) := by
    rw [EventuallyEq, quantileLaw, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with q hq1 hq
    exact rightSlope_dirac (1 / 2) ⟨hq.1, lt_of_le_of_ne hq.2 hq1⟩
  rw [MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw, Measure.map_congr hae,
    Measure.map_const, measure_univ, one_smul]

example : 1 - ∏ i, (MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw
      (revenueCurve (laws i))).real (Iic (1 / 2 : ℝ)) = 0 ∧
    1 - ∏ i, (MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw
      (revenueCurve (laws i))).real (Iio (1 / 2 : ℝ)) = 1 ∧
    ∫ z in Ioi 0, (1 - ∏ i, (MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw
      (revenueCurve (laws i))).real (Iic z)) =
    ∫ z in Ioi 0, (1 - ∏ i, (MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw
      (revenueCurve (laws i))).real (Iio z)) := by
  refine ⟨?_, ?_, integral_one_sub_prod_virtualCDF_strict⟩ <;>
  · rw [Fin.prod_univ_two, virtualLaw_laws_zero, virtualLaw_laws_one]
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iio, Set.indicator]

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_virtualSurplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_virtualSurplus

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_virtualCDF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_virtualCDF

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_positiveMaxVirtual_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_positiveMaxVirtual_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_one_sub_prod_virtualCDF_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_one_sub_prod_virtualCDF_strict

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_virtual_mul_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_virtual_mul_alloc

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.map_quantileProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_quantileProfile

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.bound_example' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bound_example

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.endpoint_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_needed

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.virtualSurplus_example' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms virtualSurplus_example

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.not_integrable_id_pareto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_integrable_id_pareto

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.irregular_limitAtZero_control' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms irregular_limitAtZero_control

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.bound_example_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bound_example_of_slices

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.revenue_mixPay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_mixPay

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.slices_control' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slices_control

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound.mixPay_slice_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixPay_slice_nonconstant

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_virtualCDF_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_virtualCDF_of_slices

end MathlibExtTest.GameTheory.MechanismDesign.VirtualSurplusBound
