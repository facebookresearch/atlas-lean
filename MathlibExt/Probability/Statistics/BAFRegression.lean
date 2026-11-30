/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# B-allele-frequency mixture regression

A finite probability model for normalized labelled-allele share. The two
homozygous classes have different clean baselines but a common mixture slope.
The exchangeable-label calculation uses the finite Bayes update after an `AA`
observation, rather than averaging the two allele frequencies with the prior.

## References

* G. Jun, M. Flickinger, K. N. Hetrick et al., *Detecting and estimating contamination
  of human DNA samples in sequencing and array-based genotype data*, American Journal
  of Human Genetics 91 (2012), 839–848, Methods, Regression-Based Method, equation (4).
  <https://doi.org/10.1016/j.ajhg.2012.09.004>
-/

public section

namespace MathlibExt.Probability.Statistics.BAFRegression

open scoped BigOperators

/-- The two homozygous classes used in the regression. -/
inductive Homozygote where
  | aa
  | bb
  deriving DecidableEq

/-- Normalized B share of a single copy, with `true` denoting B. -/
noncomputable def copyShare (b : Bool) : ℝ := if b then 1 else 0

/-- Bernoulli weight with B probability `p`. -/
noncomputable def copyWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The expectation of normalized B share for two independent copies. -/
noncomputable def expectedShare (p : ℝ) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, copyWeight p x * copyWeight p y * (copyShare x + copyShare y) / 2

/-- The two-copy expected normalized B share is the population B frequency. -/
theorem expectedShare_eq (p : ℝ) : expectedShare p = p := by
  simp [expectedShare, copyWeight, copyShare]
  ring

/-- The normalized B share of a clean homozygote. -/
noncomputable def baseline : Homozygote → ℝ
  | .aa => 0
  | .bb => 1

/-- Expected normalized share conditional on the clean homozygous genotype. -/
noncomputable def conditionalMean (g : Homozygote) (α pB : ℝ) : ℝ :=
  (1 - α) * baseline g + α * expectedShare pB

/-- The `AA` conditional mean has baseline zero. -/
theorem conditionalMean_aa (α pB : ℝ) : conditionalMean .aa α pB = α * pB := by
  simp [conditionalMean, baseline, expectedShare_eq]

/-- The `BB` conditional mean is one minus the mixed-in A share. -/
theorem conditionalMean_bb (α pA : ℝ) : conditionalMean .bb α (1 - pA) = 1 - α * pA := by
  simp [conditionalMean, baseline, expectedShare_eq]
  ring

/-- Signed covariate in the common-slope model, written using the B frequency. -/
noncomputable def covariate : Homozygote → ℝ → ℝ
  | .aa, pB => pB
  | .bb, pB => -(1 - pB)

/-- The indicator of the `AA` class, for its distinct intercept. -/
noncomputable def aaIndicator : Homozygote → ℝ
  | .aa => 1
  | .bb => 0

/-- Intercept, slope, and homozygote offset of the finite regression model. -/
structure Coefficients where
  intercept : ℝ
  slope : ℝ
  offset : ℝ

/-- A row of the fitted common-slope model. -/
noncomputable def fittedMean (c : Coefficients) (g : Homozygote) (pB : ℝ) : ℝ :=
  c.intercept + c.slope * covariate g pB + c.offset * aaIndicator g

/-- Both conditional means lie in one linear model, with slope exactly `α`. -/
theorem conditionalMean_eq_fittedMean (g : Homozygote) (α pB : ℝ) :
    conditionalMean g α pB = fittedMean ⟨1, α, -1⟩ g pB := by
  cases g <;> simp [conditionalMean, baseline, expectedShare_eq, fittedMean, covariate, aaIndicator]
  ring

/-- Residual sum of squares on a finite family of homozygous observations. -/
noncomputable def squaredError {ι : Type*} [Fintype ι] (g : ι → Homozygote)
    (pB observed : ι → ℝ) (c : Coefficients) : ℝ :=
  ∑ i, (observed i - fittedMean c (g i) (pB i)) ^ 2

/-- The ordinary least-squares specification; the contamination estimate is the fitted slope. -/
def IsLeastSquaresFit {ι : Type*} [Fintype ι] (g : ι → Homozygote)
    (pB observed : ι → ℝ) (c : Coefficients) : Prop :=
  ∀ d, squaredError g pB observed c ≤ squaredError g pB observed d

/-- With exact conditional-mean observations, the common-slope coefficients minimize the loss. -/
theorem conditionalMean_isLeastSquaresFit {ι : Type*} [Fintype ι] (g : ι → Homozygote)
    (pB : ι → ℝ) (α : ℝ) :
    IsLeastSquaresFit g pB (fun i => conditionalMean (g i) α (pB i)) ⟨1, α, -1⟩ := by
  rw [IsLeastSquaresFit]
  intro d
  unfold squaredError
  simp only [conditionalMean_eq_fittedMean, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- B frequency when B is the minor allele (`true`) or the major allele (`false`). -/
noncomputable def labelledB (f : ℝ) (bMinor : Bool) : ℝ := if bMinor then f else 1 - f

/-- Likelihood of `AA`, using two independent copies with the same labelled A frequency. -/
noncomputable def aaLikelihood (f : ℝ) (bMinor : Bool) : ℝ := (1 - labelledB f bMinor) ^ 2

/-- Posterior label probabilities after observing `AA` with an exchangeable prior. -/
noncomputable def posteriorLabel (f : ℝ) (bMinor : Bool) : ℝ :=
  ((1 / 2) * aaLikelihood f bMinor) / (∑ label : Bool, (1 / 2) * aaLikelihood f label)

/-- The denominator is positive, in particular throughout the minor-frequency interval. -/
theorem labelDenominator_pos (f : ℝ) : 0 < (1 - f) ^ 2 + f ^ 2 := by
  nlinarith [sq_nonneg (2 * f - 1)]

/-- Probability that B is minor conditional on observing `AA`. -/
theorem posteriorLabel_true (f : ℝ) :
    posteriorLabel f true = (1 - f) ^ 2 / ((1 - f) ^ 2 + f ^ 2) := by
  have hd := (labelDenominator_pos f).ne'
  simp only [posteriorLabel, Fintype.sum_bool, aaLikelihood, labelledB, ite_true,
    Bool.false_eq_true, ite_false, sub_sub_cancel]
  field_simp

/-- Probability that B is major conditional on observing `AA`. -/
theorem posteriorLabel_false (f : ℝ) :
    posteriorLabel f false = f ^ 2 / ((1 - f) ^ 2 + f ^ 2) := by
  have hd := (labelDenominator_pos f).ne'
  simp only [posteriorLabel, Fintype.sum_bool, aaLikelihood, labelledB, ite_true,
    Bool.false_eq_true, ite_false, sub_sub_cancel]
  field_simp

/-- Expected normalized B share in `AA` conditional on the unlabelled minor frequency. -/
noncomputable def exchangeableMean (α f : ℝ) : ℝ :=
  ∑ bMinor : Bool, posteriorLabel f bMinor * conditionalMean .aa α (labelledB f bMinor)

/-- Conditioning on `AA` produces the nonlinear minor-frequency mean. -/
theorem exchangeableMean_eq (α f : ℝ) :
    exchangeableMean α f = α * f * (1 - f) / ((1 - f) ^ 2 + f ^ 2) := by
  have hd := (labelDenominator_pos f).ne'
  simp only [exchangeableMean, Fintype.sum_bool, posteriorLabel_true, posteriorLabel_false,
    conditionalMean_aa, labelledB, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- The design matrix has an intercept, the signed frequency and the `AA` indicator. -/
noncomputable def regressionDesign {ι : Type*} (g : ι → Homozygote) (pB : ι → ℝ) :
    Matrix ι (Fin 3) ℝ :=
  fun i => ![1, covariate (g i) (pB i), aaIndicator (g i)]

/-- Multiplying by the coefficient vector gives the same row predictions as `fittedMean`. -/
theorem regressionDesign_mulVec {ι : Type*} (g : ι → Homozygote) (pB : ι → ℝ)
    (c : Coefficients) (i : ι) :
    (regressionDesign g pB).mulVec ![c.intercept, c.slope, c.offset] i =
      fittedMean c (g i) (pB i) := by
  simp [regressionDesign, Matrix.mulVec, dotProduct, Fin.sum_univ_three, fittedMean, mul_comm]

/-- The normal-equation coefficient vector, intended for a nonsingular Gram matrix. -/
noncomputable def olsCoefficients {ι : Type*} [Fintype ι] (X : Matrix ι (Fin 3) ℝ)
    (y : ι → ℝ) : Fin 3 → ℝ :=
  ((X.transpose * X)⁻¹).mulVec (X.transpose.mulVec y)

/-- Orthogonal unit columns leave the response coefficients unchanged. -/
theorem olsCoefficients_one (y : Fin 3 → ℝ) :
    olsCoefficients (1 : Matrix (Fin 3) (Fin 3) ℝ) y = y := by
  rw [olsCoefficients]
  simp

/-- The null-zero slope t statistic: fitted slope divided by its estimated standard error.
The inference statement assumes full column rank, more than three observations and
independent centered Gaussian errors with common positive variance. -/
noncomputable def slopeTStatistic {n : ℕ} (X : Matrix (Fin n) (Fin 3) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  let β := olsCoefficients X y
  let residualSS := ∑ i, (y i - X.mulVec β i) ^ 2
  let residualVariance := residualSS / ((n - 3 : ℕ) : ℝ)
  β 1 / Real.sqrt (residualVariance * ((X.transpose * X)⁻¹) 1 1)

end MathlibExt.Probability.Statistics.BAFRegression
