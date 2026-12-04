/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLawUpper
import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A one-buyer sale at the top atom under the sharp ex ante bound -/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

private noncomputable abbrev ν : Fin 1 → Measure ℝ := fun _ => Measure.dirac 3
private noncomputable abbrev μ := Measure.pi ν
private noncomputable def alloc (t : Fin 1 → ℝ) (_ : Fin 1) : ℝ := if 3 ≤ t 0 then 1 else 0
private noncomputable def pay (t : Fin 1 → ℝ) (i : Fin 1) : ℝ := 3 * alloc t i

private lemma hnn (i : Fin 1) : ν i (Iio 0) = 0 := by
  simp [ν, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator]

private lemma cap (r : ℝ) : (∫ v, anonymousReceipt r v ∂μ) ≤ 3 := by
  rw [expectedAnonymousRevenue_eq, Finset.univ_unique, Finset.prod_singleton]
  by_cases h : (3 : ℝ) < r
  · simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, h]
  · simpa [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, h]
      using le_of_not_gt h

example : (∫ v, anonymousReceipt 3 v ∂μ) = 3 := by
  rw [expectedAnonymousRevenue_eq]
  norm_num [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

example : lawValue (ν 0) 0 = 0 := by simp [lawValue]

-- The comparison at the top uses an inclusive upper tail, including on a quantile inside a jump.
example : triSale (lawValue (ν 0) (1 / 2)) (1 / 2) 3 ≤ acceptProb (ν 0) 3 :=
  triSale_le_acceptProb (hnn 0) (isRegular_dirac 3) (by norm_num) (by norm_num)

example : exAnteRevenue (fun i => revenueCurve (ν i)) ≤ alaeiRho * 3 :=
  exAnteRevenue_revenueCurve_le_alaeiRho_mul ν hnn (fun _ => isRegular_dirac 3) fun r _ => cap r

private lemma hm (i : Fin 1) : Measurable fun t => alloc t i :=
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
    measurable_const measurable_const

private lemma ha (i : Fin 1) (s : ℝ) : interimAlloc μ alloc i s = if 3 ≤ s then 1 else 0 := by
  obtain rfl := Subsingleton.elim i 0
  simp [interimAlloc, alloc]

private lemma hpay (i : Fin 1) (s : ℝ) :
    interimPayment μ pay i s = 3 * (if 3 ≤ s then 1 else 0) := by
  obtain rfl := Subsingleton.elim i 0
  simp [interimPayment, pay, alloc]

private lemma payBound (t : Fin 1 → ℝ) (i : Fin 1) : |pay t i| ≤ 3 := by
  unfold pay alloc; split_ifs <;> norm_num

example : (∫ t, ∑ i, pay t i ∂μ) ≤ alaeiRho * 3 := by
  have hxm : ∀ i, Measurable fun t => pay t i := fun i => measurable_const.mul (hm i)
  apply integral_sum_payment_le_alaeiRho_mul_law_of_slices ν hnn (fun _ => isRegular_dirac 3) hm
  · intro t i; unfold alloc; split_ifs <;> norm_num
  · intro t; simp [alloc]; split_ifs <;> norm_num
  · exact fun i => Integrable.of_bound (hxm i).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using payBound t i)
  · exact hasIntegrableReportSlices_of_bounded hxm payBound _
  · intro i b s _ t _; simp only [truthfulUtility, ha, hpay]; split_ifs <;> nlinarith
  · intro i; norm_num [truthfulUtility, ha, hpay]
  · exact fun r _ => cap r

-- The rule being bounded sells and takes 3, rather than satisfying the bound by collecting nothing.
example : (∫ t, ∑ i, pay t i ∂μ) = 3 := by
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have hm' : Measurable fun y : ℝ => 3 * (if 3 ≤ y then (1 : ℝ) else 0) :=
    measurable_const.mul (Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const)
  change ∫ t, (fun y : ℝ => 3 * (if 3 ≤ y then (1 : ℝ) else 0)) (t 0) ∂Measure.pi ν = 3
  rw [integral_comp_eval (μ := ν) hm'.aestronglyMeasurable, show ν 0 = Measure.dirac 3 from rfl,
    integral_dirac]
  norm_num
