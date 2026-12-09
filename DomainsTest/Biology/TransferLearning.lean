/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.TransferLearning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Transfer learning tests

Concrete two-marker examples exercise the gradient, nonzero iterates, LD blocks,
validation selection, exact summary statistics, and a mixture of distinct source effects.
`DomainsTest.Biology.TransferLearning.one_block` checks a coupled Gram matrix in one block.
-/

namespace DomainsTest.Biology.TransferLearning

open Matrix WantedExt.Biology.TransferLearningWanted
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction

private def genotypes : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
private def covariates : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
private def phenotype : Fin 2 → ℝ := ![7, -1]
private def source : Fin 2 → ℝ := ![1, 2]
private def firstSource : Fin 2 → ℝ := ![2, 0]
private def secondSource : Fin 2 → ℝ := ![0, 4]
private def validationPhenotype : Fin 2 → ℝ := ![6, -2]
private noncomputable def validationAccuracy (_ : Matrix (Fin 2) (Fin 1) ℝ)
    (y predictions : Fin 2 → ℝ) : ℝ := -∑ i, (y i - predictions i) ^ 2
private noncomputable def candidates : Finset (ℝ × ℕ) := {(1 / 4, 1), (1 / 2, 2)}
private theorem candidates_nonempty : candidates.Nonempty := by
  exact ⟨(1 / 4, 1), by simp [candidates]⟩
private theorem rates_positive : ∀ p ∈ candidates, 0 < p.1 := by
  intro p hp
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num
private abbrev facts := transferLearningUpdate 2 2 1 2 2 2
  (by decide) (by decide) (by decide) (by decide)
  genotypes covariates phenotype ![1, -1] ![1] source ![2, 3] ![1, 1] 0
  (by intro i; fin_cases i <;> norm_num [covariates])
  (by ext j; fin_cases j <;> norm_num [source])
  (by ext i; fin_cases i <;>
      norm_num [phenotype, genotypes, covariates, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two,
        Fin.sum_univ_one])
  id genotypes covariates validationPhenotype
  (by intro i; fin_cases i <;> norm_num [covariates])
  validationAccuracy candidates candidates_nonempty rates_positive
  (genotypesᵀ *ᵥ phenotype) (genotypesᵀ *ᵥ (covariates *ᵥ ![1])) genotypes
  firstSource secondSource (1 / 3) (by constructor <;> norm_num)

private noncomputable def fit (p : ℝ × ℕ) : Fin 2 → ℝ :=
  iterate p.1 (genotypesᵀ *ᵥ phenotype) (genotypesᵀ * genotypes)
    (genotypesᵀ *ᵥ (covariates *ᵥ ![1])) source p.2
private noncomputable def accuracy (β : Fin 2 → ℝ) : ℝ :=
  validationAccuracy covariates validationPhenotype (genotypes *ᵥ β)

example : HasDerivAt (fun t : ℝ => squaredLoss genotypes covariates phenotype ![1]
    (Function.update source 0 t)) (-4) 1 := by
  convert facts.1 source 0 using 1 <;>
    norm_num [source, genotypes, covariates, phenotype, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one]

example : gramDiag genotypes *ᵥ marginalEstimate genotypes phenotype = ![6, 8] := by
  rw [← facts.2.1]
  ext j
  fin_cases j <;> norm_num [genotypes, phenotype, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two,
        Fin.sum_univ_one]

example : fit (1 / 4, 1) = ![3 / 2, 3] := by
  have h := (facts.2.2.1 (1 / 4)).2 0
  dsimp only at h
  ext j
  change iterate (1 / 4) _ _ _ source 1 j = _
  rw [h j]
  fin_cases j <;>
    norm_num [iterate, genotypes, covariates, phenotype, source, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail,
      Fin.sum_univ_two, Fin.sum_univ_one]

example : iterate (1 / 4) (genotypesᵀ *ᵥ phenotype)
    (blockGram id (genotypesᵀ * genotypes))
    (genotypesᵀ *ᵥ (covariates *ᵥ ![1])) source 1 = ![3 / 2, 3] := by
  have h := (facts.2.2.2.1 (1 / 4)).2 0
  dsimp only at h
  ext j
  rw [h j]
  fin_cases j <;>
    norm_num [iterate, genotypes, covariates, phenotype, source, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one]

example (r : ℕ) : iterate (1 / 4) (genotypesᵀ *ᵥ phenotype)
    (blockGram id (genotypesᵀ * genotypes))
    (genotypesᵀ *ᵥ (covariates *ᵥ ![1])) source r = fit (1 / 4, r) := by
  apply facts.2.2.2.2.1
  intro j k h
  fin_cases j <;> fin_cases k <;>
    norm_num [genotypes, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one] at *

private theorem selected_parameters :
    selectParameters accuracy fit candidates candidates_nonempty = (1 / 2, 2) := by
  have h := facts.2.2.2.2.2.1 (genotypesᵀ *ᵥ phenotype) (genotypesᵀ * genotypes)
    (genotypesᵀ *ᵥ (covariates *ᵥ ![1])) source
  have hm : selectParameters accuracy fit candidates candidates_nonempty ∈ candidates := h.1
  have hb := h.2.2.1 (1 / 2, 2) (by simp [candidates])
  change accuracy (fit (1 / 2, 2)) ≤
    accuracy (fit (selectParameters accuracy fit candidates candidates_nonempty)) at hb
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm
  · change selectParameters accuracy fit candidates candidates_nonempty = (1 / 4, 1) at hm
    rw [hm] at hb
    norm_num [accuracy, validationAccuracy, fit, iterate, Function.iterate_succ_apply',
      update, genotypes, covariates, phenotype, validationPhenotype, source,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one] at hb
  · exact hm

example : selectedFit accuracy fit candidates candidates_nonempty = ![2, 4] ∧
    dotProduct ![1, 2] (selectedFit accuracy fit candidates candidates_nonempty) = 10 := by
  simp only [selectedFit, selected_parameters]
  constructor
  · ext j
    fin_cases j <;>
      norm_num [fit, iterate, Function.iterate_succ_apply', update, genotypes, covariates,
        phenotype, source, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one]
  · norm_num [fit, iterate, Function.iterate_succ_apply', update, genotypes, covariates,
      phenotype, source, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one]

example : iterate (1 / 4) (genotypesᵀ *ᵥ phenotype)
    (blockGram id (referenceGram 2 genotypes))
    (genotypesᵀ *ᵥ (covariates *ᵥ ![1])) source 1 = ![3 / 2, 3] := by
  have h := (facts.2.2.2.2.2.2.1 (1 / 4)).2 0
  dsimp only at h
  ext j
  rw [h j]
  fin_cases j <;>
    norm_num [iterate, referenceGram, genotypes, covariates, phenotype, source,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one]

example (α : ℝ) (r : ℕ) : iterate α (genotypesᵀ *ᵥ phenotype)
    (blockGram id (referenceGram 2 genotypes))
    (genotypesᵀ *ᵥ (covariates *ᵥ ![1])) source r =
    iterate α (genotypesᵀ *ᵥ phenotype) (blockGram id (genotypesᵀ * genotypes))
      (genotypesᵀ *ᵥ (covariates *ᵥ ![1])) source r := by
  exact facts.2.2.2.2.2.2.2.1 ⟨rfl, by simp [referenceGram], rfl⟩ α r

example : dotProduct ![1, 2]
    ((1 / 3 : ℝ) • firstSource + (1 - 1 / 3 : ℝ) • secondSource) = 6 := by
  rw [facts.2.2.2.2.2.2.2.2.1]
  norm_num [firstSource, secondSource, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]

example : iterate (1 / 4) (genotypesᵀ *ᵥ phenotype)
    (blockGram id (genotypesᵀ * genotypes)) (genotypesᵀ *ᵥ (covariates *ᵥ ![1]))
    ((1 / 3 : ℝ) • firstSource + (1 - 1 / 3 : ℝ) • secondSource) 0 =
      (1 / 3 : ℝ) • firstSource + (1 - 1 / 3 : ℝ) • secondSource :=
  facts.2.2.2.2.2.2.2.2.2 (1 / 4)

example : iterate (1 / 4) (genotypesᵀ *ᵥ phenotype)
    (blockGram id (genotypesᵀ * genotypes)) (genotypesᵀ *ᵥ (covariates *ᵥ ![1]))
    ((1 / 3 : ℝ) • firstSource + (1 - 1 / 3 : ℝ) • secondSource) 1 = ![4 / 3, 10 / 3] := by
  ext j
  fin_cases j <;>
    norm_num [iterate, Function.iterate_succ_apply', update, blockGram, genotypes,
      covariates, phenotype, firstSource, secondSource, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul,
      transpose_apply,
      mulVec, dotProduct, Function.comp_def, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]

example : iterate (1 / 4) ![7, 10] (!![1, 1; 1, 2]) ![1, 2] source 1 ≠
    iterate (1 / 4) ![7, 10] (blockGram id (!![1, 1; 1, 2])) ![1, 2] source 1 := by
  intro h
  have h0 := congrFun h 0
  norm_num [iterate, Function.iterate_succ_apply', update, blockGram, source, mulVec,
    dotProduct, Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul,
    Fin.sum_univ_two] at h0

/-- `DomainsTest.Biology.TransferLearning.one_block` preserves a coupled Gram matrix. -/
public theorem one_block (α : ℝ) (r : ℕ) :
    iterate α ![7, 10] (blockGram (fun _ : Fin 2 => (0 : Fin 1)) (!![1, 1; 1, 2]))
      ![1, 2] ![1, 2] r = iterate α ![7, 10] (!![1, 1; 1, 2]) ![1, 2] ![1, 2] r := by
  have he : blockGram (fun _ : Fin 2 => (0 : Fin 1)) (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 1; 1, 2] := by
    ext j k
    simp [blockGram]
  rw [he]

end DomainsTest.Biology.TransferLearning
