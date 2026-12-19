/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.RegionalMarginalSampling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Regional sampling checks

A four-individual, two-marker region with correlation `3 / 5` exercises conditional
means, nonzero marginal and joint covariances, approximation error, and Gaussian laws.

## Main results

* `DomainsTest.Biology.StatisticalGenetics.RegionalMarginalSampling.correlated_region`:
  specializes every sampling clause to an invertible, correlated genotype region.
* `DomainsTest.Biology.StatisticalGenetics.RegionalMarginalSampling.singular_region`:
  checks nonzero covariance and equality in the error bound without invertibility.

## References

B. J. Vilhjálmsson, J. Yang, H. K. Finucane, et al., "Modeling Linkage
Disequilibrium Increases Accuracy of Polygenic Risk Scores", American Journal of Human
Genetics 97 (2015), 576–592, Appendix A, https://doi.org/10.1016/j.ajhg.2015.09.001.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.RegionalMarginalSampling

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.StatisticalGenetics

private noncomputable def genotypes : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 7 / 5; 1, -1 / 5; -1, 1 / 5; -1, -7 / 5]

private noncomputable def correlations : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 5; 3 / 5, 1]

private theorem standardized : LDScore.IsStandardized genotypes := by
  intro j
  fin_cases j <;> norm_num [genotypes, Fin.sum_univ_succ]

private theorem correlation_eq : LDScore.ldCorr genotypes = correlations := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [LDScore.ldCorr, genotypes, correlations, Fin.sum_univ_succ]

private theorem correlations_unit : IsUnit correlations := by
  apply (Matrix.isUnit_iff_isUnit_det correlations).mpr
  norm_num [Matrix.det_fin_two, correlations]

private theorem correlations_inverse : correlations⁻¹ =
    !![25 / 16, -15 / 16; -15 / 16, 25 / 16] := by
  apply Matrix.inv_eq_left_inv
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [Matrix.mul_apply, correlations, Fin.sum_univ_succ]

private noncomputable def marginal {Ω : Type*}
    (β : Ω → EuclideanSpace ℝ (Fin 2)) (ε : Ω → EuclideanSpace ℝ (Fin 4))
    (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j => MixedModel.marginalEffect genotypes (β ω).ofLp
    (fun i z => z i) j (ε ω))

private theorem correlated_region
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Ω → EuclideanSpace ℝ (Fin 2)) (ε : Ω → EuclideanSpace ℝ (Fin 4))
    (hβ : Measurable β) (hε : Measurable ε)
    (hL2 : ∀ᵐ b ∂μ.map β, ∀ i,
      MemLp (fun e : EuclideanSpace ℝ (Fin 4) => e i) 2 (condDistrib ε β μ b))
    (hmean : ∀ᵐ b ∂μ.map β, ∀ i,
      ∫ e : EuclideanSpace ℝ (Fin 4), e i ∂condDistrib ε β μ b = 0)
    (hcov : ∀ᵐ b ∂μ.map β, ∀ i k,
      cov[fun e : EuclideanSpace ℝ (Fin 4) => e i,
        fun e : EuclideanSpace ℝ (Fin 4) => e k; condDistrib ε β μ b] =
          if i = k then 1 / 2 else 0) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := LDScore.ldCorr genotypes
    let bm := marginal β ε
    let bj := fun ω => toEuclideanLin D⁻¹ (bm ω)
    (∀ᵐ b ∂μ.map β, ∀ j,
      ∫ z : EuclideanSpace ℝ (Fin 2), z j ∂condDistrib bm β μ b =
        (toEuclideanLin D b) j) ∧
    (∀ᵐ b ∂μ.map β,
      cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0,
        fun z : EuclideanSpace ℝ (Fin 2) => z 1; condDistrib bm β μ b] = 3 / 40) ∧
    (∀ᵐ b ∂μ.map β, ∀ j,
      ∫ z : EuclideanSpace ℝ (Fin 2), z j ∂condDistrib bj β μ b = b j) ∧
    (∀ᵐ b ∂μ.map β,
      cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0,
        fun z : EuclideanSpace ℝ (Fin 2) => z 1; condDistrib bj β μ b] = -15 / 128) ∧
    (∀ᵐ b ∂μ.map β, ∀ j k,
      |cov[fun z : EuclideanSpace ℝ (Fin 2) => z j,
        fun z : EuclideanSpace ℝ (Fin 2) => z k; condDistrib bm β μ b] -
          D j k / 4| ≤ 1 / 8) ∧
    ((∀ᵐ b ∂μ.map β, condDistrib ε β μ b =
        multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) →
      ∀ᵐ b ∂μ.map β, condDistrib bm β μ b =
        multivariateGaussian (toEuclideanLin D b) ((1 / 8 : ℝ) • D)) ∧
    (∀ b : EuclideanSpace ℝ (Fin 2),
      (multivariateGaussian 0 ((1 / 4 : ℝ) • D)).map
          (fun z => toEuclideanLin D b + z) =
        multivariateGaussian (toEuclideanLin D b) ((1 / 4 : ℝ) • D)) := by
  have hc : ∀ᵐ b ∂μ.map β, ∀ i k,
      cov[fun e : EuclideanSpace ℝ (Fin 4) => e i,
        fun e : EuclideanSpace ℝ (Fin 4) => e k; condDistrib ε β μ b] =
          if i = k then 1 - (1 / 2 : ℝ) else 0 := by
    filter_upwards [hcov] with b hb
    intro i k
    simpa only [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] using hb i k
  have h := Domains.Biology.StatisticalGenetics.RegionalMarginalSampling.conditional_moments_joint_gaussian
    4 2 (by norm_num) μ genotypes standardized β ε hβ hε (1 / 2) hL2 hmean hc
  dsimp only at h
  norm_num only [Nat.cast_ofNat] at h
  obtain ⟨hm, hmc, hj, he, hg, ht⟩ := h
  let D : Matrix (Fin 2) (Fin 2) ℝ := LDScore.ldCorr genotypes
  have hD : IsUnit D := by
    rw [show D = correlations from correlation_eq]
    exact correlations_unit
  obtain ⟨hjm, hjc⟩ := hj hD
  refine ⟨hm, ?_, hjm, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hmc] with b hb
    have h01 : LDScore.ldCorr genotypes 0 1 = 3 / 5 := by
      rw [correlation_eq]
      rfl
    have hb01 := hb 0 1
    rw [h01] at hb01
    norm_num only at hb01
    exact hb01
  · filter_upwards [hjc] with b hb
    have h01 : D⁻¹ 0 1 = -15 / 16 := by
      rw [show D = correlations from correlation_eq, correlations_inverse]
      rfl
    have hb01 := hb 0 1
    rw [h01] at hb01
    norm_num only at hb01
    simpa only [marginal, neg_div] using hb01
  · exact he
  · exact hg
  · exact ht

private noncomputable def singularGenotypes : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 1; 1, 1; -1, -1; -1, -1]

private theorem singular_standardized : LDScore.IsStandardized singularGenotypes := by
  intro j
  fin_cases j <;> norm_num [singularGenotypes, Fin.sum_univ_succ]

private theorem singular_correlation : LDScore.ldCorr singularGenotypes = !![1, 1; 1, 1] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [LDScore.ldCorr, singularGenotypes, Fin.sum_univ_succ]

private theorem singular_region
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Ω → EuclideanSpace ℝ (Fin 2)) (ε : Ω → EuclideanSpace ℝ (Fin 4))
    (hβ : Measurable β) (hε : Measurable ε)
    (hL2 : ∀ᵐ b ∂μ.map β, ∀ i,
      MemLp (fun e : EuclideanSpace ℝ (Fin 4) => e i) 2 (condDistrib ε β μ b))
    (hmean : ∀ᵐ b ∂μ.map β, ∀ i,
      ∫ e : EuclideanSpace ℝ (Fin 4), e i ∂condDistrib ε β μ b = 0)
    (hcov : ∀ᵐ b ∂μ.map β, ∀ i k,
      cov[fun e : EuclideanSpace ℝ (Fin 4) => e i,
        fun e : EuclideanSpace ℝ (Fin 4) => e k; condDistrib ε β μ b] =
          if i = k then 1 / 2 else 0) :
    let bm := fun ω => (WithLp.toLp 2 (fun j =>
      MixedModel.marginalEffect singularGenotypes (β ω).ofLp (fun i z => z i) j (ε ω)) :
        EuclideanSpace ℝ (Fin 2))
    (¬IsUnit (M := Matrix (Fin 2) (Fin 2) ℝ) (LDScore.ldCorr singularGenotypes)) ∧
    (∀ᵐ b ∂μ.map β,
      cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0,
        fun z : EuclideanSpace ℝ (Fin 2) => z 1; condDistrib bm β μ b] = 1 / 8 ∧
      |cov[fun z : EuclideanSpace ℝ (Fin 2) => z 0,
        fun z : EuclideanSpace ℝ (Fin 2) => z 1; condDistrib bm β μ b] - 1 / 4| = 1 / 8) := by
  have hc : ∀ᵐ b ∂μ.map β, ∀ i k,
      cov[fun e : EuclideanSpace ℝ (Fin 4) => e i,
        fun e : EuclideanSpace ℝ (Fin 4) => e k; condDistrib ε β μ b] =
          if i = k then 1 - (1 / 2 : ℝ) else 0 := by
    filter_upwards [hcov] with b hb
    intro i k
    simpa only [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] using hb i k
  have h := Domains.Biology.StatisticalGenetics.RegionalMarginalSampling.conditional_moments_joint_gaussian
    4 2 (by norm_num) μ singularGenotypes singular_standardized β ε hβ hε
    (1 / 2) hL2 hmean hc
  dsimp only at h
  have h01 : LDScore.ldCorr singularGenotypes 0 1 = 1 := by
    rw [singular_correlation]
    rfl
  constructor
  · intro hu
    have hd := (Matrix.isUnit_iff_isUnit_det (LDScore.ldCorr singularGenotypes)).mp hu
    rw [singular_correlation] at hd
    norm_num [Matrix.det_fin_two] at hd
  · filter_upwards [h.2.1] with b hb
    have hb01 := hb 0 1
    rw [h01] at hb01
    norm_num only [Nat.cast_ofNat] at hb01
    exact ⟨hb01, by rw [hb01]; norm_num⟩

end DomainsTest.Biology.StatisticalGenetics.RegionalMarginalSampling
