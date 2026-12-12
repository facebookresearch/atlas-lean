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

private theorem fiber (m : Fin 2) : (Finset.univ.filter (fun i : Fin 2 => id i = m)) = {m} := by
  ext i
  simp

/-- Two singleton clusters at dates −1 and 0. The tested marker and the third marker are on
chromosome 1, and the admissible reference marker is heterozygous in both individuals.

Sources: Test data constructed here for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private def transect : Transect 2 3 2 where
  genotype := !![0, 1, 0; 2, 1, 2]
  chromosome := ![1, 2, 1]
  cluster := id
  occupied m := by simp only [clusterSize, fiber, Finset.card_singleton, Nat.zero_lt_one]
  date := ![⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]

private theorem freq (j : Fin 3) : transect.sampleFrequency j = 1 / 2 := by
  fin_cases j <;>
    norm_num [Transect.sampleFrequency, alleleFreq, colMean, transect, Fin.sum_univ_two]

private theorem panel : transect.referenceMarkers 0 = {1} := by
  ext k
  simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, freq,
    Finset.mem_singleton]
  fin_cases k <;> norm_num [transect]

private theorem count (j : Fin 3) (i : Fin 2) :
    transect.observedCount j i = (transect.genotype i j : ℕ) := by
  rw [Transect.observedCount, show transect.cluster = id from rfl, fiber, Finset.sum_singleton]

private theorem size (i : Fin 2) : clusterSize transect.cluster i = 1 := by
  rw [clusterSize, show transect.cluster = id from rfl, fiber, Finset.card_singleton]

private theorem weight (i : Fin 2) : transect.workingWeight 0 i = 1 / 2 := by
  norm_num [Transect.workingWeight, size]

private theorem response : transect.workingResponse 0 0 = ![-2, 2] := by
  funext i
  rw [Transect.workingResponse, count, weight, size]
  fin_cases i <;> norm_num [transect]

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
    simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, freq]
    norm_num [transect]⟩
  have hu : transect.workingResponse 1 0 = 0 := by
    funext i
    rw [Transect.workingResponse, count, weight, size]
    fin_cases i <;> norm_num [transect]
  rw [Transect.directionalSelectionTest, freq, covariance, design, hu]
  norm_num [hp, glsEstimator, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

/-- Two diploid individuals per date, with one and three allele copies at the tested marker,
respectively. The reference marker is polymorphic but has zero centered dosage in every sample.

Sources: Synthetic nonseparated example for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private def interior : Transect 4 2 2 where
  genotype := !![0, 1; 1, 1; 1, 1; 2, 1]
  chromosome := ![1, 2]
  cluster := ![0, 0, 1, 1]
  occupied m := by fin_cases m <;> decide
  date := transect.date

-- This is a fitted, nonzero score, not a first iterate. At zero drift the two fitted frequencies
-- equal the empirical frequencies 1/4 and 3/4. The working residuals vanish, and the GLS update
-- reproduces the logits at both dates. Its slope is 2 log 3 with standard error √(8/3).
example : (interior.directionalSelectionTest 0 ![-Real.log 3, Real.log 3] 0 (fun _ => 0)).map
    VariantTest.z = some (2 * Real.log 3 / √(8 / 3)) := by
  let η : Fin 2 → ℝ := ![-Real.log 3, Real.log 3]
  have hf (j : Fin 2) : interior.sampleFrequency j = 1 / 2 := by
    fin_cases j <;> norm_num [Transect.sampleFrequency, alleleFreq, colMean, interior,
      Fin.sum_univ_four]
  have hp : (interior.referenceMarkers 0).Nonempty := ⟨1, by
    simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, hf]
    norm_num [interior]⟩
  have hn (i : Fin 2) : clusterSize interior.cluster i = 2 := by fin_cases i <;> decide
  have hy (i : Fin 2) : interior.observedCount 0 i = (![1, 3] : Fin 2 → ℕ) i := by
    fin_cases i <;> decide
  have hs : Real.sigmoid (Real.log 3) = 3 / 4 := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hw (i : Fin 2) : interior.workingWeight η i = 3 / 4 := by
    rw [Transect.workingWeight, hn]
    fin_cases i <;> norm_num [η, Real.sigmoid_neg, hs]
  have hu : interior.workingResponse 0 η = η := by
    funext i
    rw [Transect.workingResponse, hy, hn, hw]
    fin_cases i <;> norm_num [η, Real.sigmoid_neg, hs]
  have hV : interior.workingCovariance 0 η 0 = !![4 / 3, 0; 0, 4 / 3] := by
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Transect.workingCovariance, hw, Matrix.diagonal]
  have hX : interior.timeDesign = !![1, -1; 1, 0] := design
  change (interior.directionalSelectionTest 0 η 0 (fun _ => 0)).map _ = _
  rw [Transect.directionalSelectionTest, hf, hu, hV, hX]
  norm_num [hp, η, glsEstimator, glsMatrix, Matrix.inv_def, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring

-- Dropping below the MAF-specific floor must not silently produce a zero score.
example : transect.directionalSelectionTest 0 0 0 (fun _ => 1) = none := by
  simp [Transect.directionalSelectionTest]

-- Both tails contribute, the boundary is included in the enrichment curve, and its baseline
-- is the whole panel. At the higher cutoff the tail is empty, not evidence of zero enrichment.
example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    ![true, false] 0 0 3 = some 2 := by
  norm_num [gwasTailEnrichment, Finset.univ_fin2, Finset.filter_singleton, Finset.filter_insert]

example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    ![true, false] 0 0 4 = none := by
  norm_num [gwasTailEnrichment, Finset.univ_fin2, Finset.filter_singleton, Finset.filter_insert]

example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![-3, 1] (fun _ => 1 / 4)
    (fun _ => false) 0 0 0 = none := by
  simp [gwasTailEnrichment]

-- With two hits, unequal MAF-adjusted expectations still give nontrivial enrichment.
-- The selected hit has baseline probability 3/4, the other 1/2: (4/3) / ((2+4/3)/2) = 4/5.
example : gwasTailEnrichment (Finset.univ : Finset (Fin 2)) ![1, -3] ![1 / 4, 1 / 2]
    (fun _ => true) (-Real.log 3) (4 * Real.log 3) 3 = some (4 / 5) := by
  have h₀ : -Real.log 3 + 4 * Real.log 3 * (1 / 4) = 0 := by ring
  have h₁ : -Real.log 3 + 4 * Real.log 3 * (1 / 2) = Real.log 3 := by ring
  have hs : Real.sigmoid (Real.log 3) = 3 / 4 := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  norm_num [gwasTailEnrichment, Finset.univ_fin2, Finset.filter_singleton, Finset.filter_insert,
    h₀, h₁, hs]

example (r : VariantTest 2) (h : r.z = -8.23) : r.significant := by
  rw [r.significant_iff, h]
  norm_num

example (r : VariantTest 2) (h : r.z = 8.2295) : ¬ r.significant := by
  rw [r.significant_iff, h]
  norm_num

#lint only unusedArguments in Domains.Biology.PopulationGenetics.DirectionalSelectionTest

end DomainsTest.Biology.PopulationGenetics.DirectionalSelectionTest
