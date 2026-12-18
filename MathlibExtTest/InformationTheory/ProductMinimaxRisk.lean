/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ProductMinimaxRisk
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExtTest.InformationTheory.ProductMinimaxRisk

private def err (θ a : Bool) : ℝ≥0∞ := if θ = a then 0 else 1
private noncomputable abbrev noData := Kernel.const Bool (Measure.dirac ())
private noncomputable abbrev fair : Measure Bool := Measure.uniformOfFinset Finset.univ

private instance : IsProbabilityMeasure fair :=
  ⟨by norm_num [fair, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

private lemma fair_err (θ : Bool) : ∫⁻ a, err θ a ∂fair = 2⁻¹ := by
  cases θ <;> simp [lintegral_fintype, fair, err]

-- Every deterministic decision misses some parameter with probability one.
example (guess : Unit → Bool) : ∃ θ : Bool, err θ (guess ()) = 1 := by
  exact ⟨!(guess ()), by cases guess () <;> rfl⟩

private lemma single_value : minimaxRisk err noData = 2⁻¹ ∧
    minimaxRisk err noData = ⨆ μ : ProbabilityMeasure Bool, bayesRisk err noData μ := by
  have hupper : minimaxRisk err noData ≤ 2⁻¹ := by
    refine iInf₂_le_of_le (Kernel.const Unit fair) (inferInstance : IsMarkovKernel _) (iSup_le ?_)
    intro θ
    simp only [Kernel.const_comp, measure_univ, one_smul]
    exact (fair_err θ).le
  have hB : bayesRisk err noData fair = 2⁻¹ := by
    rw [bayesRisk_const Measurable.of_discrete]
    have h (a : Bool) : ∫⁻ θ, err θ a ∂fair = 2⁻¹ := by
      cases a <;> simp [lintegral_fintype, fair, err]
    simp only [h, iInf_const]
  have hL : 2⁻¹ ≤ ⨆ μ : ProbabilityMeasure Bool, bayesRisk err noData μ := by
    simpa only [ProbabilityMeasure.coe_mk, hB] using
      le_iSup (fun μ : ProbabilityMeasure Bool ↦ bayesRisk err noData μ)
      (⟨fair, inferInstance⟩ : ProbabilityMeasure Bool)
  have hU : (⨆ μ : ProbabilityMeasure Bool, bayesRisk err noData μ) ≤ minimaxRisk err noData :=
    iSup_le fun μ ↦ bayesRisk_le_minimaxRisk _ _ _
  exact ⟨le_antisymm hupper (hL.trans hU), le_antisymm (hupper.trans hL) hU⟩

-- Two unobserved bits with additive error cost: randomized minimax risk is exactly one,
-- strictly better than the worst-case cost of two for a fixed pair of guesses.
example : minimaxRisk (fun θ (a : Bool × Bool) ↦ err θ.1 a.1 + err θ.2 a.2)
    (noData ∥ₖ noData) = 1 := by
  rw [finite_product_minimaxRisk_eq_add err err noData noData single_value.2 single_value.2,
    single_value.1, ENNReal.inv_two_add_inv_two]

end MathlibExtTest.InformationTheory.ProductMinimaxRisk
