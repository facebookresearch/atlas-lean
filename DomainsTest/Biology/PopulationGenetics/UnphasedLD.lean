/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.UnphasedLD

/-! # Checks for the unphased squared-LD estimator -/

public section

open Finset ProbabilityTheory MvPolynomial Domains.Biology.PopulationGenetics.UnphasedLD
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq)

-- Opposite phases are indistinguishable: both yield the double heterozygote.
example : observation (true, true) (false, false) = (1, 1) ∧
    observation (true, false) (false, true) = (1, 1) := by decide

namespace DomainsTest.Biology.PopulationGenetics.UnphasedLD

/-- The test law with mass one half each at AB and ab, zero at the other haplotypes. -/
noncomputable def coupled (h : Bool × Bool) : ℝ := if h.1 = h.2 then 1 / 2 else 0

example : genotypeProb coupled (0,0) = 1/4 ∧ genotypeProb coupled (1,1) = 1/2 ∧
    genotypeProb coupled (2,2) = 1/4 ∧ genotypeProb coupled (2,0) = 0 := by
  norm_num [genotypeProb, coupled]

-- Equal splitting does not recover the haplotype frequencies: Ab has weight 1/8, not zero.
example : eval (genotypeProb coupled) (splitWeight (true, true)) = 3/8 ∧
    eval (genotypeProb coupled) (splitWeight (true, false)) = 1/8 := by
  norm_num [splitWeight, genotypeProb, alleleFraction, coupled, Fintype.sum_prod_type,
    Fin.sum_univ_three]

-- Unbiasedness at the first eligible sample size with nonzero D and six absent genotype cells.
example : ∑ N ∈ piAntidiag univ 4, squaredLDEstimator 4 N *
    multinomialReal 4 (genotypeProb coupled) N = 1/16 := by
  have hpos (h : Bool × Bool) : 0 ≤ coupled h := by unfold coupled; split <;> norm_num
  have hsum : ∑ h, coupled h = 1 := by norm_num [coupled, Fintype.sum_prod_type]
  rw [unbiased_squaredLD le_rfl hpos hsum]
  norm_num [linkageDiseq, coupled]

-- For three individuals Lean's totalized estimator is zero, not unbiased at the coupled law.
example (N : Genotype → ℕ) : squaredLDEstimator 3 N = 0 ∧ linkageDiseq coupled ^ 2 ≠ 0 := by
  constructor
  · simp [squaredLDEstimator]
  · norm_num [linkageDiseq, coupled]

-- These cell masses form a probability law before any sample size is chosen.
example : (∀ s, 0 ≤ genotypeProb coupled s) ∧ ∑ s, genotypeProb coupled s = 1 := by
  constructor
  · apply genotypeProb_nonneg
    intro h
    unfold coupled
    split <;> norm_num
  · apply sum_genotypeProb
    norm_num [coupled, Fintype.sum_prod_type]

end DomainsTest.Biology.PopulationGenetics.UnphasedLD
