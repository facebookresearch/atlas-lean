/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.LiabilityThresholdCovariates
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Tests for the posterior mean residual liability

The hypotheses of `posterior_mean_residual_liability` hold for the standard normal law on `ℝ`
with the identity as the residual. On that space: the type 2 diabetes example of Zaitlen et al.
(2012), with one covariate (BMI), effect `c = 0.08` per BMI unit, mean BMI `26.5` and
`m = -1.44`; the prevalence `Φ(m)` at the covariate means; the values `±2 φ(0)` at `μ(t) = 0`;
and the posterior means averaging to `𝔼[ε] = 0` over the two statuses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (caseInd)
open Domains.Biology.StatisticalGenetics.LiabilityThresholdCovariates

namespace DomainsTest.Biology.StatisticalGenetics.LiabilityThresholdCovariates

/-- The standard normal law on `ℝ`, with the identity as the residual liability. -/
theorem hasLaw_id_std : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id

/-- The status `caseInd (μ + ε) 0` on the standard normal space, with `ε` the identity. -/
noncomputable def status (μ : ℝ) : ℝ → ℝ := caseInd (fun ω => μ + id ω) 0

/-- The posterior mean of the residual on the standard normal space, for status `s`. -/
noncomputable def posteriorMean (μ s : ℝ) : ℝ :=
  ∫ ω, id ω ∂(gaussianReal 0 1)[|{ω | status μ ω = s}]

variable {ι : Type*} [Fintype ι]

/-- The theorem on the standard normal space, for any covariates. -/
theorem std_posterior (c tbar t : ι → ℝ) (m : ℝ) :
    (gaussianReal 0 1).real {ω | status (∑ j, c j * (t j - tbar j) + m) ω = 1} =
        cdf (gaussianReal 0 1) (∑ j, c j * (t j - tbar j) + m) ∧
      posteriorMean (∑ j, c j * (t j - tbar j) + m) 1 =
        gaussianPDFReal 0 1 (∑ j, c j * (t j - tbar j) + m) /
          cdf (gaussianReal 0 1) (∑ j, c j * (t j - tbar j) + m) ∧
      posteriorMean (∑ j, c j * (t j - tbar j) + m) 0 =
        -(gaussianPDFReal 0 1 (∑ j, c j * (t j - tbar j) + m) /
          (1 - cdf (gaussianReal 0 1) (∑ j, c j * (t j - tbar j) + m))) := by
  obtain ⟨h1, -, -, h4, h5, -, -⟩ :=
    posterior_mean_residual_liability measurable_id hasLaw_id_std c tbar t m
  exact ⟨h1, h4, h5⟩

/-- At the covariate means `t = t̄` the case probability is `Φ(m)`. -/
example (c tbar : ι → ℝ) (m : ℝ) :
    (gaussianReal 0 1).real {ω | status (∑ j, c j * (tbar j - tbar j) + m) ω = 1} =
      cdf (gaussianReal 0 1) m := by
  rw [(std_posterior c tbar tbar m).1]
  simp

/-! ### The type 2 diabetes example of Zaitlen et al. (2012)

One covariate, BMI, with effect `c = 0.08` per unit, mean BMI `26.5` and `m = -1.44`. -/

/-- The covariate part `μ(b) = 0.08 * (b - 26.5) - 1.44` of the liability at BMI `b`. -/
noncomputable def bmiMean (b : ℝ) : ℝ :=
  ∑ j : Fin 1, (fun _ => (0.08 : ℝ)) j * ((fun _ => b) j - (fun _ => (26.5 : ℝ)) j) + -1.44

theorem bmiMean_24 : bmiMean 24 = -1.64 := by
  norm_num [bmiMean]

theorem bmiMean_35 : bmiMean 35 = -0.76 := by
  norm_num [bmiMean]

/-- A case with BMI `24` has posterior mean `φ(-1.64) / Φ(-1.64)`. -/
example : posteriorMean (bmiMean 24) 1 =
    gaussianPDFReal 0 1 (-1.64) / cdf (gaussianReal 0 1) (-1.64) := by
  rw [← bmiMean_24]
  exact (std_posterior (fun _ : Fin 1 => (0.08 : ℝ)) (fun _ => 26.5) (fun _ => 24) (-1.44)).2.1

/-- A case with BMI `24` has a larger posterior mean residual than a case with BMI `35`, and a
control with BMI `35` a more negative one than a control with BMI `24`, as Zaitlen et al.
report. -/
example : posteriorMean (bmiMean 35) 1 < posteriorMean (bmiMean 24) 1 ∧
    posteriorMean (bmiMean 35) 0 < posteriorMean (bmiMean 24) 0 := by
  obtain ⟨-, h24case, h24ctrl⟩ :=
    std_posterior (fun _ : Fin 1 => (0.08 : ℝ)) (fun _ => 26.5) (fun _ => 24) (-1.44)
  obtain ⟨-, h35case, h35ctrl⟩ :=
    std_posterior (fun _ : Fin 1 => (0.08 : ℝ)) (fun _ => 26.5) (fun _ => 35) (-1.44)
  obtain ⟨-, -, -, -, -, hcase, hctrl⟩ :=
    posterior_mean_residual_liability measurable_id hasLaw_id_std (fun _ : Fin 1 => (0.08 : ℝ))
      (fun _ => 26.5) (fun _ => 24) (-1.44)
  have hlt : bmiMean 24 < bmiMean 35 := by
    rw [bmiMean_24, bmiMean_35]
    norm_num
  exact ⟨(h35case.trans_lt ((hcase hlt).trans_eq h24case.symm)),
    (h35ctrl.trans_lt ((hctrl hlt).trans_eq h24ctrl.symm))⟩

/-! ### At `μ(t) = 0` the posterior means are `±2 φ(0)` -/

example : posteriorMean 0 1 = 2 * gaussianPDFReal 0 1 0 ∧
    posteriorMean 0 0 = -(2 * gaussianPDFReal 0 1 0) := by
  obtain ⟨-, h1, h0⟩ := std_posterior (fun _ : Fin 0 => (0 : ℝ)) 0 0 0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, cdf_gaussianReal_zero] at h1 h0
  constructor
  · rw [h1]
    ring
  · rw [h0]
    ring

/-! ### The posterior means average to `𝔼[ε] = 0` over the two statuses -/

example (c tbar t : ι → ℝ) (m : ℝ) :
    cdf (gaussianReal 0 1) (∑ j, c j * (t j - tbar j) + m) *
        posteriorMean (∑ j, c j * (t j - tbar j) + m) 1 +
      (1 - cdf (gaussianReal 0 1) (∑ j, c j * (t j - tbar j) + m)) *
        posteriorMean (∑ j, c j * (t j - tbar j) + m) 0 = 0 := by
  obtain ⟨-, -, hΦ, -, -, -, -⟩ :=
    posterior_mean_residual_liability measurable_id hasLaw_id_std c tbar t m
  obtain ⟨-, h1, h0⟩ := std_posterior c tbar t m
  rw [h1, h0]
  have hΦ0 : cdf (gaussianReal 0 1) (∑ j, c j * (t j - tbar j) + m) ≠ 0 := hΦ.1.ne'
  have hΦ1 : 1 - cdf (gaussianReal 0 1) (∑ j, c j * (t j - tbar j) + m) ≠ 0 :=
    (sub_pos.mpr hΦ.2).ne'
  field_simp
  ring

end DomainsTest.Biology.StatisticalGenetics.LiabilityThresholdCovariates
