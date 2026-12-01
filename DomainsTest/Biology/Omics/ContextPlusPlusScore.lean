/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ContextPlusPlusScore

/-! # Examples and negative controls for context++ scoring -/

namespace DomainsTest.Biology.Omics.ContextPlusPlusScore

open Domains.Biology.Omics.ContextPlusPlusScore

private def q : Quantiles := ⟨1, 3, by norm_num⟩

-- The quantile interval maps to [0,1]; outliers are not clipped.
example : q.scale 1 = 0 ∧ q.scale 3 = 1 ∧ q.scale 5 = 2 := by norm_num [Quantiles.scale, q]

-- The percentiles are in log units; log₁₀(100) is the midpoint here.
example : q.scaleLog10 ⟨100, by norm_num⟩ = 1 / 2 := by
  have h : Real.logb 10 100 = 2 := by
    rw [show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  norm_num [Quantiles.scaleLog10, Quantiles.scale, q, h]

-- Illustrative inputs, not fitted coefficients from the data.
private def model : Regression 2 where
  intercept t := if t = .eightMer then 1 else -1
  coefficient t i := if i = 0 then (if t = .eightMer then -2 else -1) else 3

private noncomputable def x (i : Fin 2) : ℝ := if i = 0 then 3 else 1 / 2

example : model.rawScore .eightMer x = -(7 / 2) ∧ model.rawScore .sixMer x = -(5 / 2) := by
  norm_num [Regression.rawScore, model, x, dotProduct, Fin.sum_univ_two]

-- The affine fit can be positive; the reported values saturate at four different ceilings.
example : (model.siteScore .eightMer (fun _ => 1) : ℝ) = -3 / 100 ∧
    (model.siteScore .sevenMerM8 (fun _ => 1) : ℝ) = -2 / 100 ∧
    (model.siteScore .sevenMerA1 (fun _ => 1) : ℝ) = -1 / 100 ∧
    (model.siteScore .sixMer (fun _ => 1) : ℝ) = 0 := by
  norm_num [Regression.siteScore, Regression.rawScore, model, SiteType.cap, dotProduct,
    Fin.sum_univ_two, min_def]

example : (model.siteScore .eightMer x : ℝ) = -(7 / 2) := by
  norm_num [Regression.siteScore, Regression.rawScore, model, x, SiteType.cap, dotProduct,
    Fin.sum_univ_two, min_def]

private def loss : LogScore := ⟨-1, by norm_num⟩
private noncomputable def half : AIR := affectedIsoformRatio 1 1 (by norm_num)
private noncomputable def distal : ProfileSite := ⟨loss, half⟩
private def proximal : ProfileSite := ⟨loss, 1⟩

example : (half : ℝ) = 1 / 2 := by norm_num [half, affectedIsoformRatio]

example : cumulativeWeightedScore [] = 0 ∧ weightedSiteScore ⟨loss, 0⟩ = 0 ∧
    weightedSiteScore proximal = -1 := by simp [proximal, loss]

-- Two distinct sites can have equal scores. On one transcript they are both counted.
example : transcriptScore ({3, 7} : Finset ℕ) (fun _ => loss) = -2 := by
  norm_num [transcriptScore, loss, Finset.sum_insert]

private theorem half_remaining : 1 - distal.repress 0 = 3 / 4 := by
  norm_num [ProfileSite.repress, ProfileSite.factor, distal, loss, half, affectedIsoformRatio,
    Real.rpow_neg_one]

example : weightedSiteScore distal = Real.logb 2 (3 / 4) := by rw [weightedSiteScore, half_remaining]

-- Two distinct sites on the same half of the molecules: 1/2 + (1/2)(1/2)² = 5/8.
private theorem shared_remaining : 1 - depletion [distal, distal] = 5 / 8 := by
  norm_num [depletion, ProfileSite.repress, ProfileSite.factor, distal, loss, half,
    affectedIsoformRatio, Real.rpow_neg_one]

-- Multiplying the two separately averaged factors instead would give 9/16, not 5/8.
example : cumulativeWeightedScore [distal, distal] ≠ weightedSiteScore distal +
    weightedSiteScore distal := by
  rw [cumulativeWeightedScore, shared_remaining, weightedSiteScore, half_remaining,
    ← Real.logb_mul (by norm_num) (by norm_num)]
  intro h
  have := Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num) h
  norm_num at this

-- Distal first is substantive: reversing these sites changes the remaining expression.
example : 1 - depletion [distal, proximal] = 3 / 8 ∧ 1 - depletion [proximal, distal] = 1 / 2 := by
  norm_num [depletion, ProfileSite.repress, ProfileSite.factor, distal, proximal, loss, half,
    affectedIsoformRatio, Real.rpow_neg_one]

-- Incorrect alternative: multiply AIR by the log score. Doubling that answer would recover -1,
-- whereas the correct doubled log score is log₂(9/16), not log₂(1/2).
example : weightedSiteScore distal ≠ (distal.air : ℝ) * (distal.score : ℝ) := by
  intro h
  have hh := congrArg (fun z : ℝ => z + z) h
  rw [weightedSiteScore, half_remaining, ← Real.logb_mul (by norm_num) (by norm_num)] at hh
  have hlog : Real.logb 2 (3 / 4 * (3 / 4)) = Real.logb 2 ((2 : ℝ) ^ (-1 : ℝ)) := by
    rw [Real.logb_rpow (by norm_num) (by norm_num), hh]
    norm_num [distal, half, affectedIsoformRatio, loss]
  have := Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _) hlog
  norm_num [Real.rpow_neg_one] at this

end DomainsTest.Biology.Omics.ContextPlusPlusScore
