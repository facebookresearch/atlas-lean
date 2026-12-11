/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.SummarizedAlleleScore
import Mathlib.Tactic.NormNum

/-!
# Tests for the summarized-data allele score estimator

Two variants with weights $1$ and $2$, risk-factor associations $1$ and $1$, outcome
associations $2$ and $4$ and unit standard errors give the estimate $10/3$; opposite weights give
a zero denominator and so the value $0$; a variant with standard error $0$ adds nothing. With the
weights $\hat\beta_{Xk}$, the estimate on two variants is the inverse-variance weighted estimate.
With equal weights and $\sigma_{Xk}^{-2} = 4\,\sigma_{Yk}^{-2}$, the estimate $13/7$ is the ratio
$13/5$ over $7/5$ of the two inverse-variance weighted means; without proportionality the identity
can still hold for particular data. Under the hypotheses of the variance theorem with the weights
$\hat\beta_{Xk}$, the standard deviation is that of the inverse-variance weighted estimate.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Biology.StatisticalGenetics.SummarizedAlleleScore

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.SummarizedAlleleScore
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ivw ivwWeight weightedMean)

/-- Weights $1, 2$, associations $1, 1$ with the risk factor and $2, 4$ with the outcome, unit
standard errors: the estimate is $(2 + 8) / (1 + 2) = 10/3$. -/
example : alleleScoreEstimate ![1, 2] ![1, 1] ![2, 4] ![1, 1] = 10 / 3 := by
  norm_num [alleleScoreEstimate, Fin.sum_univ_two]

/-- Opposite weights make the denominator $0$, so the estimate is $0$. -/
example : alleleScoreEstimate ![1, -1] ![1, 1] ![2, 4] ![1, 1] = 0 := by
  norm_num [alleleScoreEstimate, Fin.sum_univ_two]

/-- A variant with standard error $0$ adds nothing: only the first variant counts, giving
$2 / 1 = 2$. -/
example : alleleScoreEstimate ![1, 1] ![1, 5] ![2, 7] ![1, 0] = 2 := by
  norm_num [alleleScoreEstimate, Fin.sum_univ_two]

/-- With the weights $\hat\beta_X = (1, 2)$, outcome associations $(2, 4)$ and unit standard
errors, the allele score estimate is the inverse-variance weighted estimate
$(2 + 8) / (1 + 4) = 2$. -/
example : ivw ![1, 2] ![2, 4] ![1, 1] = 2 := by
  rw [← (alleleScoreEstimate_self _ _ _).1]
  norm_num [alleleScoreEstimate, Fin.sum_univ_two]

/-- The standard errors $\sigma_X = (1/2, 1)$ and $\sigma_Y = (1, 2)$ satisfy
$\sigma_{Xk}^{-2} = 4\,\sigma_{Yk}^{-2}$. -/
theorem inv_sq_eq : ∀ k, ((![1 / 2, 1] : Fin 2 → ℝ) k ^ 2)⁻¹ =
    4 * ((![1, 2] : Fin 2 → ℝ) k ^ 2)⁻¹ := by
  intro k
  fin_cases k <;> norm_num

/-- Equal weights: the estimate $(2 + 5/4) / (1 + 3/4) = 13/7$ is the ratio of the
inverse-variance weighted means $13/5$ and $7/5$. -/
example : alleleScoreEstimate (fun _ => 1) ![1, 3] ![2, 5] ![1, 2] = 13 / 7 ∧
    weightedMean (fun k => ((![1, 2] : Fin 2 → ℝ) k ^ 2)⁻¹) ![2, 5] /
      weightedMean (fun k => ((![1 / 2, 1] : Fin 2 → ℝ) k ^ 2)⁻¹) ![1, 3] = 13 / 7 := by
  have h := alleleScoreEstimate_one_of_inv_sq_eq ![1, 3] ![2, 5] ![1 / 2, 1] ![1, 2]
    (by norm_num : (4 : ℝ) ≠ 0) inv_sq_eq
  have h1 : alleleScoreEstimate (fun _ => 1) ![1, 3] ![2, 5] ![1, 2] = 13 / 7 := by
    norm_num [alleleScoreEstimate, Fin.sum_univ_two]
  exact ⟨h1, h ▸ h1⟩

/-- Without proportionality, $\sigma_X = (1, 2)$ and $\sigma_Y = (1, 1)$, the equal-weights identity
can still hold for particular data: with $\hat\beta_X = (1, 1)$ and $\hat\beta_Y = (2, 4)$ both
sides are $3$. -/
example : alleleScoreEstimate (fun _ => 1) ![1, 1] ![2, 4] ![1, 1] = 3 ∧
    weightedMean (fun k => ((![1, 1] : Fin 2 → ℝ) k ^ 2)⁻¹) ![2, 4] /
      weightedMean (fun k => ((![1, 2] : Fin 2 → ℝ) k ^ 2)⁻¹) ![1, 1] = 3 := by
  constructor <;> norm_num [alleleScoreEstimate, weightedMean, Fin.sum_univ_two]

/-- With the weights $\hat\beta_{Xk}$ and pairwise uncorrelated outcome associations of
variances $\sigma_{Yk}^2$, the standard deviation of the allele score estimate is
$(\sum_k \hat\beta_{Xk}^2 \sigma_{Yk}^{-2})^{-1/2}$, that of the inverse-variance weighted
estimate. -/
example {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (bX seY : ι → ℝ) {bY : ι → Ω → ℝ} (hL2 : ∀ k, MemLp (bY k) 2 μ)
    (hcov : ∀ i j, i ≠ j → cov[bY i, bY j; μ] = 0) (hvar : ∀ k, Var[bY k; μ] = seY k ^ 2) :
    Real.sqrt (Var[fun ω => alleleScoreEstimate bX bX (fun k => bY k ω) seY; μ]) =
      (Real.sqrt (∑ k, ivwWeight bX seY k))⁻¹ := by
  rw [(variance_alleleScoreEstimate bX bX seY hL2 hcov hvar).2]
  exact (alleleScoreEstimate_self bX (fun _ => 0) seY).2

end DomainsTest.Biology.StatisticalGenetics.SummarizedAlleleScore
