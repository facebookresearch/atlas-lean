/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.FindorWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for the FINDOR weights: equal odds ratios give weight one, the weights scale away any
common factor in the odds ratios, a bin with no estimated non-nulls gets weight zero and its
markers are never declared significant, and a worked two-bin example. -/

namespace DomainsTest.Biology.StatisticalGenetics.FindorWeights

open MathlibExt.Probability.Statistics.MultipleTesting
open Domains.Biology.StatisticalGenetics.FindorWeights

/-- A bin whose estimated non-null proportion is zero has odds ratio zero. -/
example (π₀ π₁ : Fin 2 → ℝ) (b : Fin 2) (h : π₁ b = 0) : oddsRatio π₀ π₁ b = 0 := by
  rw [oddsRatio, h, zero_div]

/-- A bin of weight zero contributes no rejection unless its p-value is at most zero, so no
marker of such a bin is declared significant at a positive p-value. -/
example (α : ℝ) (π₀ π₁ : Fin 2 → ℝ) (bin : Fin 3 → Fin 2) (p : Fin 3 → ℝ) (j : Fin 3)
    (hw : markerWeight π₀ π₁ bin j = 0) (hp : 0 < p j) :
    j ∉ rejections α π₀ π₁ bin p := by
  rw [rejections, mem_weightedBonferroniRejections, markerWeight] at *
  rw [hw]
  simp only [mul_zero, zero_div, not_le]
  exact hp

/-- With every bin at the same nonzero odds ratio, every weight is one. -/
example (π₀ π₁ : Fin 2 → ℝ) (c : ℝ) (hc : c ≠ 0) (hconst : ∀ b, oddsRatio π₀ π₁ b = c)
    (b : Fin 2) : binWeight π₀ π₁ b = 1 := by
  rw [binWeight, hconst b, Fin.sum_univ_two, hconst 0, hconst 1]
  rw [show ((2 : ℕ) : ℝ)⁻¹ * (c + c) = c by norm_num; ring]
  exact div_self hc

/-- Scaling every odds ratio by a nonzero constant leaves the weights unchanged: only the
relative enrichment of the bins matters. -/
example (π₀ π₁ π₀' π₁' : Fin 2 → ℝ) (c : ℝ) (hc : 0 < c)
    (hscale : ∀ b, oddsRatio π₀' π₁' b = c * oddsRatio π₀ π₁ b) (b : Fin 2) :
    binWeight π₀' π₁' b = binWeight π₀ π₁ b := by
  have hsum' : ∑ b', oddsRatio π₀' π₁' b' = c * ∑ b', oddsRatio π₀ π₁ b' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => hscale b'
  rw [binWeight, binWeight, hscale b, hsum']
  rw [mul_comm ((2 : ℕ) : ℝ)⁻¹ (c * _), mul_assoc]
  rw [mul_div_mul_left _ _ (ne_of_gt hc), mul_comm (∑ b', oddsRatio π₀ π₁ b') ((2 : ℕ) : ℝ)⁻¹]

/-- A worked example: two bins whose non-null odds are `1` and `3` get weights `1/2` and
`3/2`, so the enriched bin's threshold is three times the other's. -/
example :
    binWeight ![(1 : ℝ), 1] ![(1 : ℝ), 3] 0 = 1 / 2 ∧
      binWeight ![(1 : ℝ), 1] ![(1 : ℝ), 3] 1 = 3 / 2 := by
  constructor <;>
    · rw [binWeight, oddsRatio, Fin.sum_univ_two, oddsRatio, oddsRatio]
      norm_num

/-- The predicted statistic is the null expectation `1` when no annotation carries signal and
there is no confounding. -/
example (N : Fin 3 → ℝ) (ldscore : Fin 3 → Fin 2 → ℝ) (j : Fin 3) :
    predictedChiSq N ldscore (fun _ => 0) 0 j = 1 := by
  simp [predictedChiSq]

/-- The predicted statistic grows with the LD score of an enriched annotation. -/
example (N : Fin 3 → ℝ) (ldscore ldscore' : Fin 3 → Fin 1 → ℝ) (τ : Fin 1 → ℝ) (α : ℝ)
    (j : Fin 3) (hN : 0 ≤ N j) (hτ : 0 ≤ τ 0) (h : ldscore j 0 ≤ ldscore' j 0) :
    predictedChiSq N ldscore τ α j ≤ predictedChiSq N ldscore' τ α j := by
  rw [predictedChiSq, predictedChiSq, Fin.sum_univ_one, Fin.sum_univ_one]
  have : τ 0 * ldscore j 0 ≤ τ 0 * ldscore' j 0 := by nlinarith
  nlinarith

end DomainsTest.Biology.StatisticalGenetics.FindorWeights
