/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ContinuousDistributions
public import MathlibExt.Probability.Quantile
import MathlibExt.Probability.Statistics.NormalTheory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Confidence-interval validation metric

## i. Overview

At one operating condition, compare a fixed model prediction with the mean of repeated
measurements. The estimated model error is the prediction minus the sample mean. Reflecting the
Student t-interval for the population mean gives an interval for the prediction minus that mean.
The reflection preserves the coverage event, so the exact finite-sample normal coverage follows
from the existing two-sided t-interval theorem. The sample mean and Bessel-corrected sample
variance are the same statistics used by the data-level chemistry t-interval.

This metric treats the model prediction as fixed and quantifies agreement with the population
mean of the experimental measurements. It does not correct experimental bias, account for
numerical error in the prediction, or determine whether the model is adequate for an intended use.

## ii. Key results

* `validationErrorEstimate` and `validationInterval` compute the estimated error and its closed
  validation interval from a finite sample.
* `validationInterval_eq_image` identifies this set as the reflection of the Student t-interval.
* `validationInterval_coverage_normal` gives exact coverage for independent normal measurements
  with a common mean and nonzero variance. The asymptotic coverage statement for general i.i.d.
  samples is separate and is not proved here.

## iii. Table of contents

* A. Estimated error and validation interval
* B. Reflection of the Student t-interval
* C. Exact normal coverage

## iv. References

* W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and
  Experiment: Validation Metrics*, SAND2005-4302, §4.1.2, equations (7), (9), (14) and (15).
  <https://www.osti.gov/servlets/purl/876365>
-/

@[expose] public section

namespace PhyslibExt.ValidationConfidenceInterval

open MathlibExt.Probability.ContinuousDistributions (sampleStdDev studentTInterval)
open MathlibExt.Probability.FiniteProbability
  (sampleMean sampleMean_eq_sum_div sampleVarUnbiased sampleVarUnbiased_eq_sum_div)
open MeasureTheory ProbabilityTheory

/-! ## A. Estimated error and validation interval -/

/-- Estimated model error at one operating condition: the fixed prediction minus the sample mean
of the experimental responses. The intended sample size is `n ≥ 2`. -/
noncomputable def validationErrorEstimate {n : ℕ} (model : ℝ) (x : Fin n → ℝ) : ℝ :=
  model - sampleMean x

/-- Closed validation interval centered at `model - sampleMean x` with half-width
`tcrit * √(sampleVarUnbiased x) / √n`. For inference use `n ≥ 2` and the upper `α/2` critical point
of Student's t distribution on `n - 1` degrees of freedom. -/
noncomputable def validationInterval {n : ℕ} (model : ℝ) (x : Fin n → ℝ)
    (tcrit : ℝ) : Set ℝ :=
  let center := validationErrorEstimate model x
  let halfWidth := tcrit * Real.sqrt (sampleVarUnbiased x) / Real.sqrt (n : ℝ)
  Set.Icc (center - halfWidth) (center + halfWidth)

/-- An error lies in the validation interval iff its distance from the estimate is at most the
Student t half-width. -/
lemma mem_validationInterval_iff {n : ℕ} (model : ℝ) (x : Fin n → ℝ) (tcrit e : ℝ) :
    e ∈ validationInterval model x tcrit ↔
      |validationErrorEstimate model x - e| ≤
        tcrit * Real.sqrt (sampleVarUnbiased x) / Real.sqrt (n : ℝ) := by
  simp only [validationInterval, Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-! ## B. Reflection of the Student t-interval -/

/-- The validation interval for the first `n` observations contains `model - μ` exactly when the
corresponding Student t-interval contains `μ`. This is an algebraic identity, not a law of `X`. -/
lemma sub_mem_validationInterval_iff {Ω : Type*} (model : ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (tcrit μ : ℝ) :
    model - μ ∈ validationInterval model (fun i : Fin n => X i ω) tcrit ↔
      μ ∈ studentTInterval X n tcrit ω := by
  simp only [validationInterval, validationErrorEstimate, studentTInterval, sampleStdDev,
    Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The validation interval for the first `n` observations is the image of their Student t-interval
under the reflection `μ ↦ model - μ`. -/
lemma validationInterval_eq_image {Ω : Type*} (model : ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (tcrit : ℝ) :
    validationInterval model (fun i : Fin n => X i ω) tcrit =
      (fun μ : ℝ => model - μ) '' studentTInterval X n tcrit ω := by
  ext e
  constructor
  · intro he
    have hreflect : model - (model - e) = e := by ring
    have hmem : model - (model - e) ∈
        validationInterval model (fun i : Fin n => X i ω) tcrit := by rwa [hreflect]
    exact ⟨model - e, (sub_mem_validationInterval_iff model X n ω tcrit (model - e)).mp hmem,
      hreflect⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact (sub_mem_validationInterval_iff model X n ω tcrit μ).mpr hμ

/-! ## C. Exact normal coverage -/

/-- For an i.i.d. normal sample of size `n ≥ 2` with population mean `μ` and nonzero variance,
the validation interval covers the true model error `model - μ` with probability exactly
`1 - α`. It uses the upper `α/2` Student t critical point on `n - 1` degrees of freedom,
where `0 < α < 1`. -/
theorem validationInterval_coverage_normal {n : ℕ} (hn : 2 ≤ n) (model μ : ℝ)
    {v : NNReal} (hv : v ≠ 0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Fin n → ℝ}
    (hX : HasLaw X (Measure.pi fun _ : Fin n => gaussianReal μ v) P) :
    P.real {ω | model - μ ∈ validationInterval model (X ω)
      (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))} = 1 - α := by
  rw [← one_sample_t_interval_coverage_eq hn μ hv hα hX]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_validationInterval_iff, validationErrorEstimate,
    sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fintype.card_fin]
  rw [show model - (∑ i, X ω i) / n - (model - μ) = -((∑ i, X ω i) / n - μ) by ring, abs_neg]

end PhyslibExt.ValidationConfidenceInterval
