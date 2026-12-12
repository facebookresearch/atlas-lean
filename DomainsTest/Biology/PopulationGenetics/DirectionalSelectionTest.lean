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
open scoped NNReal
open MathlibExt.Probability.Statistics.LinearModel.AverageInformation (precision)
open MathlibExt.Probability.FiniteProbability (sampleVar sampleMean_eq_sum_div)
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
  individualDate := ![⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]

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

-- The first GLS step for the separated marker gives slope 4. Its updated second logit is 2,
-- not the supplied zero, so it cannot produce any fitted result (or a significance call).
example : transect.directionalSelectionTest 0 0 0 (fun _ => 0) = none := by
  have h : transect.workingLogitUpdate 0 0 0 1 = 2 := by
    norm_num [Transect.workingLogitUpdate, Transect.workingCoefficients, response, covariance,
      design, glsEstimator, glsMatrix, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  have hn : ¬ transect.IsStationaryFit 0 0 0 (fun _ => 0) := by
    intro hf
    have he := congrFun hf.2.2.2.2.1 1
    rw [h] at he
    norm_num at he
  simp [Transect.directionalSelectionTest, hn]

private theorem panelOne : transect.referenceMarkers 1 = {0, 2} := by
  ext k
  simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, freq,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases k <;> norm_num [transect]

-- Rewrite the entire panel-dependent construction at once, including the domain Fin s.card.
private theorem loco_on_panel {N M C : ℕ} (d : Transect N M C) (j : Fin M) (s : Finset (Fin M))
    (h : d.referenceMarkers j = s) : d.locoRelationship j = clusterRelationship d.cluster
      (genotypeRelationship (fun i (l : Fin s.card) =>
        ((d.genotype i (s.orderEmbOfFin rfl l) : ℕ) : ℝ))
        (fun l => d.sampleFrequency (s.orderEmbOfFin rfl l))) :=
  congrArg (fun t : Finset (Fin M) => clusterRelationship d.cluster (genotypeRelationship
    (fun i (l : Fin t.card) => ((d.genotype i (t.orderEmbOfFin rfl l) : ℕ) : ℝ))
    (fun l => d.sampleFrequency (t.orderEmbOfFin rfl l)))) h

private theorem kinshipOne : transect.locoRelationship 1 = !![2, -2; -2, 2] := by
  let s : Finset (Fin 3) := {0, 2}
  let e := s.orderEmbOfFin (k := 2) (by decide)
  have he : (![0, 2] : Fin 2 → Fin 3) = e := by
    apply Finset.orderEmbOfFin_unique
    · intro l
      fin_cases l <;> decide
    · intro a b hab
      fin_cases a <;> fin_cases b <;> norm_num at *
  ext i k
  rw [loco_on_panel transect 1 _ panelOne]
  change clusterRelationship id (genotypeRelationship
    (fun (i : Fin 2) (l : Fin 2) => ((transect.genotype i (e l) : ℕ) : ℝ))
    (fun l => transect.sampleFrequency (e l))) (id i) (id k) = _
  rw [clusterRelationship_apply_of_injective Function.injective_id]
  simp only [genotypeRelationship, Fin.sum_univ_two, freq, ← he]
  fin_cases i <;> fin_cases k <;> norm_num [transect]

-- Same counts, dates and logits: the LOCO off-diagonal doubles the drift contribution to the
-- variance of the difference. Discarding the off-diagonal would incorrectly give 8 instead of 12.
example : transect.slopeVariance 1 0 1 = 12 ∧ transect.slopeVariance 1 0 0 = 4 := by
  have hv : transect.workingCovariance 1 0 1 = !![4, -2; -2, 4] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Transect.workingCovariance, weight, kinshipOne, Matrix.diagonal]
  norm_num [Transect.slopeVariance, hv, covariance, design, Matrix.inv_def,
    Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]

-- The heterozygous marker has an actual neutral fixed point, not just a zero working slope.
example : (transect.directionalSelectionTest 1 0 0 (fun _ => 0)).map VariantTest.z = some 0 := by
  have hu : transect.workingResponse 1 0 = 0 := by
    funext i
    rw [Transect.workingResponse, count, weight, size]
    fin_cases i <;> norm_num [transect]
  have hP : precision transect.timeDesign (transect.workingCovariance 1 0 0) = 0 := by
    rw [covariance, design]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [precision, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  have hs : transect.IsStationaryFit 1 0 0 (fun _ => 0) := by
    simp only [Transect.IsStationaryFit, Transect.workingLogitUpdate, Transect.driftScore, hP, hu]
    norm_num [freq, panelOne, Transect.slopeVariance, covariance, design,
      Transect.workingCoefficients, hu, glsEstimator, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  simp [Transect.directionalSelectionTest, hs, VariantTest.z, Transect.workingCoefficients,
    glsEstimator, hu]

/-- Three singleton clusters. The first two have the same date but opposite reference-marker
dosages; their contrast remains after fitting the two fixed effects.

Sources: Synthetic test of Akbari et al., Methods, Eqs. (1), (3)–(4), and the drift floor. -/
private def residualContrast : Transect 3 2 3 where
  genotype := !![1, 0; 1, 2; 1, 1]
  chromosome := ![1, 2]
  cluster := id
  occupied i := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  date := ![⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]
  individualDate := ![⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, le_rfl⟩]

-- The logits are already fixed, but the REML drift score is −1/3. At τ=1 this is not a fit
-- for floor 0; it *is* stationary for floor 1. Testing only the logits or only feasibility
-- would accept both, and requiring a zero score at the boundary would reject both.
example : residualContrast.directionalSelectionTest 0 0 1 (fun _ => 0) = none ∧
    (residualContrast.directionalSelectionTest 0 0 1 (fun _ => 1)).isSome := by
  let d := residualContrast
  have hf (j : Fin 2) : d.sampleFrequency j = 1 / 2 := by
    fin_cases j <;> norm_num [Transect.sampleFrequency, alleleFreq, colMean, d, residualContrast,
      Fin.sum_univ_three]
  have hpanel : d.referenceMarkers 0 = {1} := by
    ext k
    simp only [Transect.referenceMarkers, Finset.mem_filter, Finset.mem_univ, true_and, hf,
      Finset.mem_singleton]
    fin_cases k <;> norm_num [d, residualContrast]
  have hK : d.locoRelationship 0 = !![2, -2, 0; -2, 2, 0; 0, 0, 0] := by
    ext i k
    rw [loco_on_panel d 0 _ hpanel]
    change clusterRelationship id (genotypeRelationship
      (fun (a : Fin 3) (l : Fin 1) => ((d.genotype a
        (({1} : Finset (Fin 2)).orderEmbOfFin (by decide) l) : ℕ) : ℝ))
      (fun l => d.sampleFrequency (({1} : Finset (Fin 2)).orderEmbOfFin (by decide) l)))
      (id i) (id k) = _
    rw [clusterRelationship_apply_of_injective Function.injective_id]
    simp only [genotypeRelationship, Finset.orderEmbOfFin_singleton, hf, Fin.sum_univ_one]
    fin_cases i <;> fin_cases k <;> norm_num [d, residualContrast]
  have hn (i : Fin 3) : clusterSize d.cluster i = 1 := by fin_cases i <;> decide
  have hy (i : Fin 3) : d.observedCount 0 i = 1 := by fin_cases i <;> decide
  have hu : d.workingResponse 0 0 = 0 := by
    funext i
    norm_num [Transect.workingResponse, hn, hy]
  have hX : d.timeDesign = !![1, -1; 1, -1; 1, 0] := by
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  have hV : d.workingCovariance 0 0 1 = !![4, -2, 0; -2, 4, 0; 0, 0, 2] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Transect.workingCovariance, Transect.workingWeight, hK, hn, Matrix.diagonal]
  have hW : (d.workingCovariance 0 0 1)⁻¹ =
      !![1/3, 1/6, 0; 1/6, 1/3, 0; 0, 0, 1/2] := by
    apply Matrix.inv_eq_right_inv
    rw [hV]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, one_apply]
  have hP : precision d.timeDesign (d.workingCovariance 0 0 1) =
      !![1/12, -(1/12), 0; -(1/12), 1/12, 0; 0, 0, 0] := by
    rw [precision, hW, hX]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  have hs : d.driftScore 0 0 1 = -(1/3) := by
    norm_num [Transect.driftScore, hu, hP, hK, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have hi : d.workingLogitUpdate 0 0 1 = 0 := by
    simp [Transect.workingLogitUpdate, Transect.workingCoefficients, glsEstimator, hu]
  have ht : d.date 0 ≠ d.date 2 := by
    intro h
    have e := congrArg Subtype.val h
    change (-1 : ℝ) = 0 at e
    norm_num at e
  have hv := d.slopeVariance_pos ht 0 0 1
  change 0 < d.slopeVariance 0 0 1 at hv
  change d.directionalSelectionTest _ _ _ _ = none ∧ _
  constructor
  · have hnfit : ¬ d.IsStationaryFit 0 0 1 (fun _ => 0) := by
      norm_num [Transect.IsStationaryFit, hf, hpanel, hi, hv, hs]
    simp [Transect.directionalSelectionTest, hnfit]
  · apply (d.test_isSome_iff 0 0 1 (fun _ => 1)).mpr
    norm_num [Transect.IsStationaryFit, hf, hpanel, hi, hv, hs]

/-- Two diploid individuals per date, with one and three allele copies at the tested marker,
respectively. The reference marker is polymorphic but has zero centered dosage in every sample.

Sources: Synthetic nonseparated example for Akbari et al., Methods, Eqs. (1), (3)–(4). -/
private noncomputable def interior : Transect 4 2 2 where
  genotype := !![0, 1; 1, 1; 1, 1; 2, 1]
  chromosome := ![1, 2]
  cluster := ![0, 0, 1, 1]
  occupied m := by fin_cases m <;> decide
  date := transect.date
  individualDate := ![⟨-(3 / 2), by norm_num⟩, ⟨-(1 / 2), by norm_num⟩, ⟨0, le_rfl⟩, ⟨0, le_rfl⟩]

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
  have hP : precision interior.timeDesign (interior.workingCovariance 0 η 0) = 0 := by
    rw [hX, hV]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [precision, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  have hb : interior.workingCoefficients 0 η 0 = ![Real.log 3, 2 * Real.log 3] := by
    rw [Transect.workingCoefficients, hX, hV, hu]
    funext i
    fin_cases i <;> norm_num [η, glsEstimator, glsMatrix, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  have hv : interior.slopeVariance 0 η 0 = 8 / 3 := by
    rw [Transect.slopeVariance, hX, hV]
    norm_num [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
  have hfix : interior.workingLogitUpdate 0 η 0 = η := by
    simp only [Transect.workingLogitUpdate, hb, hX, NNReal.coe_zero, zero_smul, zero_mulVec,
      add_zero]
    funext i
    fin_cases i <;> norm_num [η, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hscore : interior.driftScore 0 η 0 = 0 := by simp [Transect.driftScore, hP]
  have hc : interior.IsStationaryFit 0 η 0 (fun _ => 0) := by
    norm_num [Transect.IsStationaryFit, hf, hp, hv, hfix, hscore]
  change (interior.directionalSelectionTest 0 η 0 (fun _ => 0)).map _ = _
  simp [Transect.directionalSelectionTest, hc, VariantTest.z, hb, hv]

-- Individuals at −3/2, −1/2, 0, 0 have variance 3/8. Repeating their cluster means −1, 0
-- would give 1/4 instead. Both the slope and the drift below come from the unclustered fit.
example (r : VariantTest interior.unclustered 0 (fun _ => 0)) :
    interior.individualTrendShare r = varianceShare
      (interior.unclustered.workingCoefficients 0 r.logits r.drift 1) (3 / 8) r.drift := by
  have h : sampleVar (fun i => (interior.individualDate i : ℝ)) = 3 / 8 := by
    norm_num [sampleVar, sampleMean_eq_sum_div, interior, Fin.sum_univ_four]
  rw [Transect.individualTrendShare, h]

-- Dropping below the MAF-specific floor must not silently produce a zero score.
example : transect.directionalSelectionTest 0 0 0 (fun _ => 1) = none := by
  have hn : ¬ transect.IsStationaryFit 0 0 0 (fun _ => 1) := fun h =>
    (by norm_num : ¬ (1 : ℝ≥0) ≤ 0) h.2.2.1
  simp [Transect.directionalSelectionTest, hn]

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

example (r : VariantTest transect 1 (fun _ => 0)) (h : r.z = -8.23) : r.significant := by
  rw [r.significant_iff, h]
  norm_num

example (r : VariantTest transect 1 (fun _ => 0)) (h : r.z = 8.2295) : ¬ r.significant := by
  rw [r.significant_iff, h]
  norm_num

#lint only unusedArguments in Domains.Biology.PopulationGenetics.DirectionalSelectionTest

end DomainsTest.Biology.PopulationGenetics.DirectionalSelectionTest
