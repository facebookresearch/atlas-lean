/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DirectionalSelectionTest
import Batteries.Tactic.Lint

/-! # Tests of the single-variant time-transect statistic -/

open Matrix
open Domains.Biology.PopulationGenetics.LogitLinearMixedModel
open MathlibExt.Biology.StatisticalGenetics.Eigenstrat (alleleFreq)
open MathlibExt.Probability.Statistics.PCA (colMean)
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares (glsMatrix)
open MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge (glsEstimator)

namespace DomainsTest.Biology.PopulationGenetics.DirectionalSelectionTest

/-- Two singleton clusters at dates −1 and 0. The tested marker and the third marker are on
chromosome 1, and the admissible reference marker is heterozygous in both individuals.

Sources: Test data constructed here for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private def transect : Transect 2 3 2 where
  genotype := !![0, 1, 0; 2, 1, 2]
  chromosome := ![1, 2, 1]
  cluster := id
  occupied m := by simp [clusterSize]
  date := ![⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]

private theorem freq (j : Fin 3) : transect.sampleFrequency j = 1 / 2 := by
  fin_cases j <;>
    norm_num [Transect.sampleFrequency, alleleFreq, colMean, transect, Fin.sum_univ_two]

private theorem panel : transect.referenceMarkers 0 = {1} := by
  ext k
  fin_cases k <;> norm_num [Transect.referenceMarkers, freq, transect]

private theorem count (i : Fin 2) : transect.observedCount 0 i = (![0, 2] : Fin 2 → ℕ) i := by
  fin_cases i <;> simp [Transect.observedCount, transect]

private theorem weight (i : Fin 2) : transect.workingWeight 0 i = 1 / 2 := by
  norm_num [Transect.workingWeight, clusterSize, transect]

private theorem response : transect.workingResponse 0 0 = ![-2, 2] := by
  funext i
  rw [Transect.workingResponse, count, weight]
  fin_cases i <;> norm_num [transect, clusterSize]

private theorem covariance (j : Fin 3) : transect.workingCovariance j 0 0 = !![2, 0; 0, 2] := by
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [Transect.workingCovariance, weight, Matrix.diagonal]

private theorem design : transect.timeDesign = !![1, -1; 1, 0] := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

-- At working logits zero and zero drift, the two binomial pseudo-observations are −2 and 2.
-- Their fitted slope is 4, its standard error is 2, and hence the signed working score is 2.
-- This is one update, not a claim of convergence on completely separated observations.
example : (transect.directionalSelectionTest 0 0 0 (fun _ => 0)).map VariantTest.z = some 2 := by
  rw [Transect.directionalSelectionTest, freq, panel, response, covariance, design]
  norm_num [glsEstimator, glsMatrix, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.vecHead, Matrix.vecTail, Real.sqrt_eq_iff_mul_self_eq]

-- At the heterozygous marker the two clusters have the same observed frequency; the update is null.
example : (transect.directionalSelectionTest 1 0 0 (fun _ => 0)).map VariantTest.z = some 0 := by
  have hp : (transect.referenceMarkers 1).Nonempty := ⟨0, by
    norm_num [Transect.referenceMarkers, freq, transect]⟩
  have hu : transect.workingResponse 1 0 = 0 := by
    funext i
    rw [Transect.workingResponse, weight]
    fin_cases i <;> norm_num [Transect.observedCount, transect, clusterSize]
  rw [Transect.directionalSelectionTest, freq, covariance, design, hu]
  norm_num [hp, glsEstimator, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

-- Dropping below the MAF-specific floor must not silently produce a zero score.
example : transect.directionalSelectionTest 0 0 0 (fun _ => 1) = none := by
  simp [Transect.directionalSelectionTest]

-- Both tails contribute, the boundary is included in the enrichment curve, and its baseline
-- is the whole panel. At the higher cutoff the tail is empty, not evidence of zero enrichment.
example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    ![true, false] 0 0 3 = some 2 := by
  norm_num [gwasTailEnrichment, Finset.univ_fin2, Finset.filter_insert]

example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    ![true, false] 0 0 4 = none := by
  norm_num [gwasTailEnrichment, Finset.univ_fin2, Finset.filter_insert]

example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    (fun _ => false) 0 0 0 = none := by
  simp [gwasTailEnrichment]

example (r : VariantTest 2) (h : r.z = -8.23) : r.significant := by
  rw [r.significant_iff, h]
  norm_num

example (r : VariantTest 2) (h : r.z = 8.2295) : ¬ r.significant := by
  rw [r.significant_iff, h]
  norm_num

#lint only unusedArguments in Domains.Biology.PopulationGenetics.DirectionalSelectionTest

end DomainsTest.Biology.PopulationGenetics.DirectionalSelectionTest
