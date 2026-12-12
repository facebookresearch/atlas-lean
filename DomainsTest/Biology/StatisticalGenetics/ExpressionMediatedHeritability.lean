/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.ExpressionMediatedHeritability
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory StatisticalGenetics.ExpressionMediation
open scoped ENNReal

namespace ExpressionMediationTest

-- Uniform outcomes of two independent signs: one standardized genotype and one gene effect.
private noncomputable def μ : Measure (Fin 4) := (4⁻¹ : ℝ≥0∞) • Measure.count

private instance : IsProbabilityMeasure μ :=
  ⟨by simpa [μ] using ENNReal.inv_mul_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)⟩

private lemma average (f : Fin 4 → ℝ) : (∫ ω, f ω ∂μ) = (f 0 + f 1 + f 2 + f 3) / 4 := by
  simp only [μ, integral_smul_measure, integral_count, Fin.sum_univ_four]
  norm_num
  ring

private def genotype (_ : Unit) (ω : Fin 4) : ℝ := if ω.val < 2 then 1 else -1

private def geneEffect (ω : Fin 4) : ℝ := if ω.val % 2 = 0 then 1 else -1

-- Both genes mediate the *same* sign through one marker. Each squared gene effect has mean 1,
-- and the cis-heritability of each gene is 1, but the cross term survives: 4, not 2.
example : causalMediatedHeritability μ (Finset.univ : Finset (Fin 2)) genotype
      (fun _ _ _ => 1) (fun _ => geneEffect) = 4 ∧
    (∫ ω, geneEffect ω ^ 2 ∂μ) = 1 ∧
    meanCisHeritability (S := Unit) μ (Finset.univ : Finset (Fin 2)) (fun _ _ _ => 1) = 1 := by
  rw [causalMediatedHeritability, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  norm_num [meanCisHeritability, cisHeritability, mediatedEffect, average, Fin.sum_univ_two,
    genotype, geneEffect, Fin.isValue]

-- With one constant gene effect and one centered sign, the cross moment really is zero.
-- Both cis effects equal one, and this time the gene-count formula gives the variance: two.
example : causalMediatedHeritability μ (Finset.univ : Finset (Fin 2)) genotype
    (fun _ _ _ => 1) (fun i ω => if i = 0 then 1 else geneEffect ω) = 2 := by
  rw [causalMediatedHeritability, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  norm_num [mediatedEffect, average, Fin.sum_univ_two, genotype, geneEffect, Fin.isValue]

-- Restricting the same correlated-gene model to a single gene removes the cross term.
example : causalMediatedHeritability μ ({0} : Finset (Fin 2)) genotype
    (fun _ _ _ => 1) (fun _ => geneEffect) = 1 := by
  rw [causalMediatedHeritability, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  norm_num [mediatedEffect, average, genotype, geneEffect, Fin.isValue]

example : causalNonmediatedHeritability μ genotype (fun _ _ => 3) = 9 := by
  rw [causalNonmediatedHeritability, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  norm_num [average, genotype, Fin.isValue]

-- Genotype, expression-mediated effect and residual enter the phenotype in different terms.
example : phenotype genotype (fun _ _ => 3) (fun _ (_ : Fin 2) _ => 1)
    (fun _ => geneEffect) (fun _ => 5) 0 = 10 := by
  norm_num [phenotype, mediatedEffect, genotype, geneEffect, Fin.sum_univ_two]

-- Squaring before averaging matters: correlations 0 and −1 capture half the causal variance.
example : assayedComponents (Finset.univ : Finset (Fin 2))
    (fun i => if i = 0 then 0 else -1) (3 / 8) (1 / 8) = (3 / 16, 5 / 16) := by
  norm_num [assayedComponents, meanSquaredGeneticCorrelation, Fin.sum_univ_two]

example {G : Type*} (r : G → ℝ) (hm hn : ℝ) : assayedComponents ∅ r hm hn = (0, hn + hm) := by
  simp [assayedComponents, meanSquaredGeneticCorrelation]

end ExpressionMediationTest
