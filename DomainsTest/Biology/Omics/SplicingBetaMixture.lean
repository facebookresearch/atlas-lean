/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SplicingBetaMixture
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the mixture of betas used to model population splicing levels. -/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Omics.SplicingBetaMixture
open Cslib.MachineLearning.Bayesian (binomialKernel)

namespace DomainsTest.Biology.Omics.SplicingBetaMixture

private noncomputable def weights : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 3, 1 / 6]

private theorem weights_sum : ∑ i, weights i = 1 := by
  norm_num [weights, Fin.sum_univ_three]

/-- These unequal weights and positive, nonidentical shape pairs satisfy the hypotheses. -/
example : IsProbabilityMeasure (betaMixture weights ![1, 2, 3] ![3, 2, 1]) := by
  apply isProbabilityMeasure_betaMixture weights_sum <;> intro i <;> fin_cases i <;> norm_num

/-- One weight of one and two weights of zero leave exactly the `Beta(2, 1)` law here. -/
example : betaMixture (Pi.single (1 : Fin 3) 1) ![3, 2, 1] ![2, 1, 3] = betaMeasure 2 1 := by
  simpa using betaMixture_single (1 : Fin 3) ![3, 2, 1] ![2, 1, 3]

private theorem betaMeasure_one_one : betaMeasure 1 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [betaMeasure, ← withDensity_indicator_one measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · norm_num [betaPDF, betaPDFReal, beta, hx, show 0 < x ∧ x < 1 from hx, Real.Gamma_two]
  · simp [betaPDF, betaPDFReal, hx, show ¬ (0 < x ∧ x < 1) from hx]

private theorem uniform_mixture_tail (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (betaMixture weights (fun _ => 1) (fun _ => 1)).real (Ici t) = 1 - t := by
  rw [exonFrequency_eq_sum weights t (fun _ => zero_lt_one) (fun _ => zero_lt_one)]
  have hinter : Ici t ∩ Ioo (0 : ℝ) 1 = Ico t 1 \ {0} := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_sdiff, mem_Ico, mem_singleton_iff]
    constructor
    · exact fun ⟨h, hx, hx'⟩ => ⟨⟨h, hx'⟩, hx.ne'⟩
    · exact fun ⟨⟨h, hx'⟩, hx⟩ => ⟨h, lt_of_le_of_ne (ht.1.trans h) (Ne.symm hx), hx'⟩
  have htail : (betaMeasure 1 1).real (Ici t) = 1 - t := by
    rw [betaMeasure_one_one, measureReal_def, Measure.restrict_apply measurableSet_Ici, hinter,
      measure_sdiff_null (measure_singleton 0), Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  simp only [htail, ← Finset.sum_mul, ← NNReal.coe_sum, weights_sum, NNReal.coe_one, one_mul]

/-- The exon frequency at threshold `0` is one for this uniform mixture. -/
example : (betaMixture weights (fun _ => 1) (fun _ => 1)).real (Ici 0) = 1 := by
  simpa using uniform_mixture_tail 0 (by norm_num)

/-- The exon frequency at threshold `1` is zero, even with the inclusive tail. -/
example : (betaMixture weights (fun _ => 1) (fun _ => 1)).real (Ici 1) = 0 := by
  simpa using uniform_mixture_tail 1 (by norm_num)

/-- At the paper's usual threshold of `1/20`, the uniform mixture gives `19/20`. -/
example : (betaMixture weights (fun _ => 1) (fun _ => 1)).real (Ici (1 / 20)) = 19 / 20 := by
  rw [uniform_mixture_tail _ (by norm_num)]
  norm_num

/-- With weights `1/2, 1/3, 1/6` on `Beta(1, 3)`, `Beta(2, 2)`, `Beta(3, 1)`, the component
masses for one event read and two cognate reads are `3/10, 3/10, 3/20`, giving `11/40`. -/
example : (binomialKernel 3 ∘ₘ betaMixture weights ![1, 2, 3] ![3, 2, 1]) {1} =
    ENNReal.ofReal (11 / 40) := by
  rw [binomialKernel_comp_betaMixture]
  · rw [← ENNReal.toReal_eq_toReal_iff' (by
      simp [Fin.sum_univ_three, ENNReal.mul_ne_top]) ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top]
    simp only [Fin.sum_univ_three, ENNReal.toReal_mul, ENNReal.coe_toReal, weights]
    norm_num [Nat.choose_one_right, beta, Real.Gamma_ofNat_eq_factorial, ENNReal.toReal_ofReal]
  all_goals intro i; fin_cases i <;> norm_num

end DomainsTest.Biology.Omics.SplicingBetaMixture
