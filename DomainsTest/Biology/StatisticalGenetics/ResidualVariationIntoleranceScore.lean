/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ResidualVariationIntoleranceScore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for residual variation intolerance scoring

Checks strict frequency and annotation filtering, rank-deficient orthogonality,
and a full-rank fit with nonzero residual variation and all three score signs.

Source: S. Petrovski, Q. Wang, E. L. Heinzen, A. S. Allen, and D. B. Goldstein,
"Genic Intolerance to Functional Variation and the Interpretation of Personal Genomes",
PLoS Genetics 9 (2013), e1003709, https://doi.org/10.1371/journal.pgen.1003709.
-/

namespace DomainsTest.Biology.ResidualVariationIntoleranceScore

open Matrix
open WantedExt.Biology.ResidualVariationIntoleranceScoreWanted
open MathlibExt.Probability.Statistics.LinearModel

private theorem annotation_filter :
    commonFunctionalVariants (Fin 6) Finset.univ
      (fun v => decide (v ≠ 5)) (fun v => decide (v = 0 ∨ v = 3))
      (fun v => decide (v = 1)) (fun v => decide (v = 2 ∨ v = 5))
      ![1, 1, 1, 0, 1, 1] 0 = {0, 1, 2} := by
  ext v
  fin_cases v <;> norm_num [commonFunctionalVariants]

private def coding : Fin 5 → Finset ℕ :=
  ![{0}, {1, 2}, {3, 4, 5}, {6, 7, 8, 9}, {10, 11, 12, 13, 14}]

private def functional (v : ℕ) : Bool := decide (v ∈ ({0, 3, 6, 7, 10} : Finset ℕ))

private def burden : Fin 5 → ℝ := ![1, 2, 3, 4, 5]

private def response : Fin 5 → ℝ := ![1, 0, 1, 2, 1]

private noncomputable def coefficients : Fin 2 → ℝ := ![2 / 5, 1 / 5]

private theorem counts :
    (fun g => ((coding g).card : ℝ)) = burden ∧
    (fun g => ((commonFunctionalVariants ℕ (coding g)
      (fun _ => true) functional (fun _ => false) (fun _ => false)
      (fun _ => 1) 0).card : ℝ)) = response := by
  constructor <;> funext g <;> fin_cases g <;>
    norm_num [coding, burden, response, commonFunctionalVariants, functional,
      Finset.filter_insert, Finset.filter_singleton, Finset.filter_empty]

private theorem burden_count (g : Fin 5) : ((coding g).card : ℝ) = burden g :=
  congrFun counts.1 g

private theorem response_count (g : Fin 5) :
    ((commonFunctionalVariants ℕ (coding g)
      (fun _ => true) functional (fun _ => false) (fun _ => false)
      (fun _ => 1) 0).card : ℝ) = response g :=
  congrFun counts.2 g

private theorem minimizes (γ : Fin 2 → ℝ) :
    (∑ g, (response g - coefficients 0 - coefficients 1 * burden g) ^ 2) ≤
      ∑ g, (response g - γ 0 - γ 1 * burden g) ^ 2 := by
  norm_num [Fin.sum_univ_succ, response, coefficients, burden]
  nlinarith [sq_nonneg (γ 0 + 3 * γ 1 - 1), sq_nonneg (γ 1 - 1 / 5)]

private def design : Matrix (Fin 5) (Fin 2) ℝ := fun g => ![1, burden g]

private theorem full_rank : IsUnit (designᵀ * design) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
    design, burden, Fin.sum_univ_succ]

private theorem fit_and_scores :
    coefficients = olsEstimator design response ∧
    (fun g => coefficients 0 + coefficients 1 * burden g) = hatMatrix design *ᵥ response ∧
    let r := fun g => response g - coefficients 0 - coefficients 1 * burden g
    let σ := Real.sqrt ((∑ g, r g ^ 2) / ((5 : ℝ) - 2))
    let d := fun g => σ * Real.sqrt (1 - hatMatrix design g g)
    ∃! S : Fin 5 → ℝ, (∀ g, S g = r g / d g) ∧
      (∀ g, 0 < d g →
        (S g = 0 ↔ response g = coefficients 0 + coefficients 1 * burden g) ∧
        (S g < 0 ↔ response g < coefficients 0 + coefficients 1 * burden g) ∧
        (0 < S g ↔ coefficients 0 + coefficients 1 * burden g < response g)) := by
  have h := residual_variation_intolerance_score 5 ℕ coding
    (fun _ => true) functional (fun _ => false) (fun _ => false)
    (fun _ => 1) 0 coefficients (by
      simpa only [burden_count, response_count] using minimizes)
  dsimp only at h
  simp only [burden_count, response_count] at h
  exact h.2.2.2 full_rank

private noncomputable def residual (g : Fin 5) : ℝ :=
  response g - coefficients 0 - coefficients 1 * burden g

private theorem positive_variances :
    0 < (∑ g, (burden g - (∑ i, burden i) / (5 : ℝ)) ^ 2) ∧
    0 < (∑ g, (residual g - (∑ i, residual i) / (5 : ℝ)) ^ 2) := by
  norm_num [Fin.sum_univ_succ, residual, response, coefficients, burden]

private theorem zero_correlation : sampleCorrelation 5 residual burden = 0 := by
  have h := residual_variation_intolerance_score 5 ℕ coding
    (fun _ => true) functional (fun _ => false) (fun _ => false)
    (fun _ => 1) 0 coefficients (by
      simpa only [burden_count, response_count] using minimizes)
  dsimp only at h
  simp only [burden_count, response_count] at h
  exact h.2.2.1 positive_variances.1 positive_variances.2

private noncomputable def denominator (g : Fin 5) : ℝ :=
  Real.sqrt ((∑ g, residual g ^ 2) / ((5 : ℝ) - 2)) *
    Real.sqrt (1 - hatMatrix design g g)

private theorem denominator_positive (g : Fin 5) : 0 < denominator g := by
  apply mul_pos
  · apply Real.sqrt_pos.2
    norm_num [Fin.sum_univ_succ, residual, response, coefficients, burden]
  · apply Real.sqrt_pos.2
    fin_cases g <;>
      norm_num [hatMatrix, olsMatrix_eq, design, burden, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.inv_def, Matrix.det_fin_two,
        Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct, Matrix.transpose,
        Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ]

private theorem score_signs :
    ∃ S : Fin 5 → ℝ, (∀ g, S g = residual g / denominator g) ∧
      S 2 = 0 ∧ S 1 < 0 ∧ 0 < S 3 := by
  obtain ⟨S, ⟨hs, hsign⟩, _⟩ := fit_and_scores.2.2
  refine ⟨S, hs, ?_, ?_, ?_⟩
  · exact ((hsign 2 (denominator_positive 2)).1).2 (by
      norm_num [response, coefficients, burden])
  · exact ((hsign 1 (denominator_positive 1)).2.1).2 (by
      norm_num [response, coefficients, burden])
  · exact ((hsign 3 (denominator_positive 3)).2.2).2 (by
      norm_num [response, coefficients, burden])

private def constant_coding : Fin 3 → Finset ℕ := ![{0, 1}, {2, 3}, {4, 5}]

private def constant_functional (v : ℕ) : Bool := decide (v ∈ ({2, 4, 5} : Finset ℕ))

private theorem rank_deficient :
    let X := fun g => ((constant_coding g).card : ℝ)
    let Y := fun g => ((commonFunctionalVariants ℕ (constant_coding g)
      (fun _ => true) constant_functional (fun _ => false) (fun _ => false)
      (fun _ => 1) 0).card : ℝ)
    (∑ g, (Y g - 1)) = 0 ∧ (∑ g, X g * (Y g - 1)) = 0 := by
  have hc : (fun g => ((constant_coding g).card : ℝ)) = (fun _ => 2) := by
    funext g
    fin_cases g <;> norm_num [constant_coding]
  have hy : (fun g => ((commonFunctionalVariants ℕ (constant_coding g)
      (fun _ => true) constant_functional (fun _ => false) (fun _ => false)
      (fun _ => 1) 0).card : ℝ)) = ![0, 1, 2] := by
    funext g
    fin_cases g <;> norm_num [constant_coding, commonFunctionalVariants,
      constant_functional, Finset.filter_insert, Finset.filter_singleton,
      Finset.filter_empty]
  have h := residual_variation_intolerance_score 3 ℕ constant_coding
    (fun _ => true) constant_functional (fun _ => false) (fun _ => false)
    (fun _ => 1) 0 ![1, 0] (by
      change ∀ γ : Fin 2 → ℝ, _
      intro γ
      have hcx := congrFun hc
      have hyy := congrFun hy
      simp only [hcx, hyy]
      norm_num [Fin.sum_univ_succ]
      nlinarith [sq_nonneg (γ 0 + 2 * γ 1 - 1)])
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩

end DomainsTest.Biology.ResidualVariationIntoleranceScore
