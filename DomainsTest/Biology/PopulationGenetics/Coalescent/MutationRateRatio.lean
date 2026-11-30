/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.MutationRateRatio
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Checks for observed mutation-rate estimates and ratios of population means -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.MutationRateRatio

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.MutationRateRatio

-- Supplementary Methods (pp. 5–6): the global estimate uses site counts, not allele counts.
-- Bound the reported rounded value rather than asserting equality to its decimal rounding.
example : ∃ r, countRatioEstimate (12 / 10 ^ 9) 199611214 488236 = some r ∧
    2935 / 10 ^ 14 < r ∧ r < 2945 / 10 ^ 14 := by
  refine ⟨(12 / 10 ^ 9) * (488236 / 199611214), ?_, ?_, ?_⟩ <;> norm_num [countRatioEstimate]
  rfl

-- Unequal target sizes distinguish correction by lRef/lNew from its reciprocal.
example : targetAdjustedEstimate 3 6 2 12 8 = some 6 ∧ countRatioEstimate 3 12 8 = some 2 := by
  constructor <;> norm_num [targetAdjustedEstimate, countRatioEstimate] <;> rfl

-- Even an observed zero in both classes is not an estimate of zero.
example (r : ℝ≥0) : countRatioEstimate r 0 0 = none ∧
    targetAdjustedEstimate r 4 3 0 0 = none ∧ targetAdjustedEstimate r 4 3 8 0 = some 0 ∧
    targetAdjustedEstimate r 0 3 8 2 = none ∧ targetAdjustedEstimate r 4 0 8 2 = none := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  simp [targetAdjustedEstimate]
  rfl

-- A made-up positive estimate does not solve the observed moment equation.
example : targetAdjustedEstimate 3 6 2 12 8 ≠ some 2 := by
  rw [ne_eq, targetAdjustedEstimate_eq_some_iff (by decide) (by decide) (by decide)]
  norm_num

-- A common one-branch genealogy (length 3), followed by independent Poisson reference and
-- new-class marks at intensities 2 * 4 and 3 * 5. The means are 24 and 45. Despite a positive
-- denominator in the ratio of means, a sample with no reference-class sites has positive mass.
private def len (_ _ : Unit) : ℝ≥0 := 3

private noncomputable def marks (r : ℝ≥0) : Kernel Unit (Unit → ℕ) :=
  branchMutationKernel r len (by fun_prop)

private instance (r : ℝ≥0) : IsMarkovKernel (marks r) := by unfold marks; infer_instance

private abbrev Sample := Unit × ((Unit → ℕ) × (Unit → ℕ))

private noncomputable def experiment : Measure Sample :=
  Measure.dirac () ⊗ₘ (marks (2 * 4) ×ₖ marks (3 * 5))

private instance : IsProbabilityMeasure experiment := by unfold experiment; infer_instance

private theorem jointLaw : HasCondDistrib Prod.snd Prod.fst
    (marks (2 * 4) ×ₖ marks (3 * 5)) experiment := by
  refine ⟨aemeasurable_id, ?_⟩
  unfold experiment
  rw [(measurePreserving_fst_compProd _ _).map_eq]
  exact Measure.map_id

example : experiment[segSites (fun p : Sample => p.2.2)] /
    experiment[segSites (fun p : Sample => p.2.1)] = (15 / 8 : ℝ) ∧
    0 < experiment {p | segSites (fun q : Sample => q.2.1) p = 0} := by
  have h₁ : HasCondDistrib (fun p : Sample => p.2.1) Prod.fst (marks (2 * 4)) experiment := by
    simpa only [Kernel.fst_prod] using jointLaw.fst
  have h₂ : HasCondDistrib (fun p : Sample => p.2.2) Prod.fst (marks (3 * 5)) experiment := by
    simpa only [Kernel.snd_prod] using jointLaw.snd
  have hi : Integrable (fun p : Sample => ((∑ b, len p.1 b : ℝ≥0) : ℝ)) experiment := by
    simp [len]
  have ht : 0 < ∫ p : Sample, ((∑ b, len p.1 b : ℝ≥0) : ℝ) ∂experiment := by simp [len]
  refine ⟨?_, measure_segSites_zero_pos (r := 2 * 4) (len := len) h₁⟩
  convert integral_segSites_ratio (r₁ := 2) (r₂ := 3) (l₁ := 4) (l₂ := 5)
    measurable_fst h₁ h₂ hi hi rfl ht (by norm_num) using 1
  norm_num

-- The smallest admissible Kingman sample (n=2) permits a zero numerator rate.
example : (∫ p, segSites Prod.snd p / (harmonic (2 - 1) : ℝ) ∂kingmanMutationMeasure 2 0) /
    (∫ p, segSites Prod.snd p / (harmonic (2 - 1) : ℝ) ∂kingmanMutationMeasure 2 12) = 0 := by
  convert watterson_mean_ratio (n := 2) le_rfl (r₁ := 2) (r₂ := 0) (l₁ := 3) (l₂ := 5)
    (by norm_num) using 1 <;> norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.MutationRateRatio
