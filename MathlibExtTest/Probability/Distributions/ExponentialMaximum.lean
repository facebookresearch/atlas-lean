/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ExponentialMaximum
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.NormNum

/-! # Tests for the maximum of independent exponential random variables

Under the product of copies of the exponential law of rate `r`, the coordinates are independent
with that law. The expected maximum of one coordinate equals the mean `∫ x ∂(expMeasure r)` of the
exponential law; the expected maximum of two is `3 / (2 r)`; and the probability that two
coordinates are at most `t` is the square of the distribution function. -/

namespace MathlibExtTest.Probability.Distributions.ExponentialMaximum

open MeasureTheory ProbabilityTheory

variable {r : ℝ}

private theorem coords_hasLaw (hr : 0 < r) (m : ℕ) (i : Fin m) :
    HasLaw (fun ω : Fin m → ℝ => ω i) (expMeasure r) (Measure.pi fun _ => expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  exact (measurePreserving_eval (fun _ : Fin m => expMeasure r) i).hasLaw

private theorem coords_indep (hr : 0 < r) (m : ℕ) :
    iIndepFun (fun (i : Fin m) (ω : Fin m → ℝ) => ω i) (Measure.pi fun _ => expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  exact iIndepFun_pi (X := fun _ x => x) fun _ => measurable_id.aemeasurable

/-- One coordinate: the expected maximum is the mean of the exponential law. -/
example (hr : 0 < r) : ∫ ω, ⨆ i : Fin 1, ω i ∂(Measure.pi fun _ : Fin 1 => expMeasure r) =
    ∫ x, x ∂(expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [integral_iSup_of_hasLaw_expMeasure hr (fun i => measurable_pi_apply i) (coords_hasLaw hr 1)
    (coords_indep hr 1), integral_id_expMeasure hr]
  simp

/-- Two coordinates: the expected maximum is `3 / (2 r)`. -/
example (hr : 0 < r) :
    ∫ ω, ⨆ i : Fin 2, ω i ∂(Measure.pi fun _ : Fin 2 => expMeasure r) = 3 / (2 * r) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [integral_iSup_of_hasLaw_expMeasure hr (fun i => measurable_pi_apply i) (coords_hasLaw hr 2)
    (coords_indep hr 2), Fintype.card_fin, Finset.sum_Icc_succ_top (by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  field_simp
  norm_num

/-- The distribution function of the maximum of two coordinates is the square of `F_r`. -/
example (hr : 0 < r) (t : ℝ) :
    (Measure.pi fun _ : Fin 2 => expMeasure r).real {ω | ⨆ i, ω i ≤ t} =
      cdf (expMeasure r) t ^ 2 := by
  have := isProbabilityMeasure_expMeasure hr
  rw [(coords_indep hr 2).measureReal_iSup_le t]
  simp_rw [cdf_eq_real]
  rw [Fin.prod_univ_two, sq]
  congr 1 <;> exact (coords_hasLaw hr 2 _).measureReal_eq (p := fun y => y ≤ t) measurableSet_Iic

end MathlibExtTest.Probability.Distributions.ExponentialMaximum
