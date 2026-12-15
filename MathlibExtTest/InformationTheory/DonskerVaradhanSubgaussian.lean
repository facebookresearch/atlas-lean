/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DonskerVaradhanSubgaussian
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic

/-!
# Tests for expectations under a change of measure of finite relative entropy

* For a measurable function with values in `[0, 1]`, Hoeffding's lemma makes `f - ∫ f dν`
  sub-Gaussian with variance proxy `1 / 4`, and the bound reads
  `|∫ f dμ - ∫ f dν| ≤ √(KL(μ ‖ ν) / 2)`, the bound that Pinsker's inequality gives for one test
  function.
* With `μ = ν` the relative entropy is `0`, and the bound forces the two expectations to agree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal
open MathlibExt.InformationTheory.DonskerVaradhanSubgaussian

namespace MathlibExtTest.InformationTheory.DonskerVaradhanSubgaussian

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

/-- For a measurable function with values in `[0, 1]`,
`|∫ f dμ - ∫ f dν| ≤ √(KL(μ ‖ ν) / 2)`. -/
theorem abs_integral_sub_integral_le_sqrt_half [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKL : klDiv μ ν ≠ ⊤) {f : α → ℝ} (hf : Measurable f) (h01 : ∀ x, f x ∈ Set.Icc 0 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ √((klDiv μ ν).toReal / 2) := by
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := ν) hf.aemeasurable
    (Filter.Eventually.of_forall h01)
  have h := (abs_integral_sub_integral_le_sqrt hKL hf hsub).2
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
    simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  rw [hc] at h
  convert h using 2
  ring

/-- Under `μ = ν` the bound is `0`. -/
example [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Measurable f) {c : ℝ≥0}
    (hsub : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂ν) c ν) :
    |∫ x, f x ∂ν - ∫ x, f x ∂ν| ≤ √(2 * c * (klDiv ν ν).toReal) :=
  (abs_integral_sub_integral_le_sqrt (by simp [klDiv_self]) hf hsub).2

/-- Exponential moments under `ν` give integrability under `μ` when `KL(μ ‖ ν) < ∞`. -/
example [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hKL : klDiv μ ν ≠ ⊤) {f : α → ℝ}
    (hf : Measurable f) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ := by
  refine (integrable_of_integrable_exp_abs hKL hf ?_).1
  refine Integrable.of_bound (hf.abs.exp).aestronglyMeasurable (exp 1)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine exp_le_exp.2 ?_
  rw [abs_of_nonneg (h01 x).1]
  exact (h01 x).2

end MathlibExtTest.InformationTheory.DonskerVaradhanSubgaussian
