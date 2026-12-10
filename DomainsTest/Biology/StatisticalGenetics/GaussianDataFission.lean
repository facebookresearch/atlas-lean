/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.GaussianDataFission
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Gaussian fission examples

A nonzero singular covariance and a standardized genotype matrix exercise Gaussian fission,
pseudo-summary laws and a nonzero reference-LD mismatch.

Source: L. Xu, Y. Dong, X. Zeng, Z. Bian, G. Zhou, L. Guan and H. Zhao,
"MIXPRS enables multi-population and multi-method polygenic risk scores using summary
statistics", Nature Genetics (2026), Methods, Step 1, Theorem 1 and ideal/practical
pseudo-GWAS subsampling. https://doi.org/10.1038/s41588-026-02637-4.
-/

namespace DomainsTest.Biology.GaussianDataFission

open MeasureTheory ProbabilityTheory Matrix WithLp
open MathlibExt.Biology.StatisticalGenetics
open WantedExt.Biology.GaussianDataFissionWanted
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

private def singular : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

private lemma singular_psd : singular.PosSemidef := by
  have h : singular = (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)))ᵀ *
      (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [singular, Matrix.mul_apply, Fin.sum_univ_one]
  rw [h]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)))

example (μ : EuclideanSpace ℝ (Fin 2)) :
    let P := (multivariateGaussian μ singular).prod (multivariateGaussian 0 singular)
    IndepFun (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      ω.1 + (2 : ℝ) • ω.2) (fun ω => ω.1 - (2 : ℝ)⁻¹ • ω.2) P ∧
    P.map (fun ω => ω.1 + (2 : ℝ) • ω.2) = multivariateGaussian μ ((5 : ℝ) • singular) ∧
    P.map (fun ω => ω.1 - (2 : ℝ)⁻¹ • ω.2) =
      multivariateGaussian μ ((5 / 4 : ℝ) • singular) := by
  dsimp only
  have h := (gaussian_data_fission
    ((multivariateGaussian μ singular).prod (multivariateGaussian 0 singular))
    2 2 (by norm_num)).1 μ singular singular_psd Prod.fst Prod.snd
    measurable_fst measurable_snd (indepFun_prod measurable_id measurable_id)
    (by rw [Measure.map_fst_prod]; simp) (by rw [Measure.map_snd_prod]; simp)
  simpa only [show 1 + (2 : ℝ) ^ 2 = 5 by norm_num,
    show 1 + ((2 : ℝ)⁻¹) ^ 2 = 5 / 4 by norm_num] using h

private def genotypes : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]

private lemma standardized : LDScore.IsStandardized genotypes := by
  intro k
  fin_cases k
  norm_num [genotypes, Fin.sum_univ_two]

private lemma ld_identity : PolygenicRiskScore.ldMatrix genotypes = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [PolygenicRiskScore.ldMatrix_apply, LDScore.ldCorr, genotypes, Fin.sum_univ_two]

private noncomputable def estimates (β : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  toLp 2 (GenomicPrediction.marginalEstimate genotypes (genotypes *ᵥ β + ofLp x))

example (β : Fin 1 → ℝ) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
    let Q := P.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
    let B := fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => estimates β ω.1
    let G := fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => ω.2
    P.map (estimates β) = multivariateGaussian (toLp 2 β) ((1 / 2 : ℝ) • 1) ∧
    IndepFun (pseudoTrain B G 1 2 2) (pseudoTune B G 1 2 2) Q ∧
    Q.map (pseudoTrain B G 1 2 2) = multivariateGaussian (toLp 2 β) ((5 / 2 : ℝ) • 1) ∧
    Q.map (pseudoTune B G 1 2 2) = multivariateGaussian (toLp 2 β) ((5 / 8 : ℝ) • 1) ∧
    (∀ a b : EuclideanSpace ℝ (Fin 1),
      cov[fun ω => ⟪a, pseudoTrain B G 1 2 2 ω - toLp 2 β⟫,
        fun ω => ⟪b, pseudoTune B G 1 2 2 ω - toLp 2 β⟫; Q] = 0) ∧
    cov[fun ω => ⟪toLp 2 ![1], pseudoTrain B G ((2 : ℝ) • 1) 2 2 ω - toLp 2 β⟫,
      fun ω => ⟪toLp 2 ![1], pseudoTune B G ((2 : ℝ) • 1) 2 2 ω - toLp 2 β⟫; Q] = -1 / 2 := by
  dsimp only
  have h := (gaussian_data_fission (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)
    1 2 (by norm_num)).2 2 (by norm_num) genotypes standardized β id measurable_id
    (by rw [Measure.map_id])
  dsimp only at h
  rcases h with ⟨_, hlaw, _, _, _, _, _, _, _, hind, htrain, htune, hzero, href⟩
  rw [ld_identity] at hlaw hind htrain htune hzero href
  simp only [one_mulVec] at hlaw htrain htune hzero href
  have hmismatch := href ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (PosSemidef.one.smul (by norm_num)) (toLp 2 ![1]) (toLp 2 ![1])
  norm_num [trainSize, tuneSize] at hlaw htrain htune
  refine ⟨?_, hind, ?_, ?_, hzero, ?_⟩
  · change (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
      (fun x => toLp 2 (GenomicPrediction.marginalEstimate genotypes
        (genotypes *ᵥ β + ofLp x))) = _
    simpa only [multivariateGaussian_zero_one] using hlaw
  · simpa only [estimates, multivariateGaussian_zero_one] using htrain
  · simpa only [estimates, multivariateGaussian_zero_one] using htune
  · norm_num [dotProduct, mulVec, Fin.sum_univ_one] at hmismatch
    simpa only [estimates, multivariateGaussian_zero_one, neg_div] using hmismatch

example : trainSize 2 2 = (2 / 5 : ℝ) ∧ tuneSize 2 2 = (8 / 5 : ℝ) := by
  norm_num [trainSize, tuneSize]

end DomainsTest.Biology.GaussianDataFission
