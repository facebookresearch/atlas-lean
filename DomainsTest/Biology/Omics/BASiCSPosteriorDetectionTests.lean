/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.BASiCSPosteriorDetection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact boundary tests for the BASiCS posterior decision rules -/

open Domains.Biology.Omics.BASiCSPosteriorDetection
open MathlibExt.Probability.Statistics.MultipleTesting

private noncomputable def twoProbabilities : Fin 2 → ℝ := ![9 / 10, 1 / 5]

private theorem selected_two (α : ℝ) (h : α < 1 / 5) :
    selectedGenes twoProbabilities α = Finset.univ := by
  ext i
  fin_cases i <;> simp [twoProbabilities] <;> linarith

private theorem selected_one (α : ℝ) (h₀ : 1 / 5 ≤ α) (h₁ : α < 9 / 10) :
    selectedGenes twoProbabilities α = {0} := by
  ext i
  fin_cases i <;> simp [twoProbabilities] <;> linarith

private theorem selected_none (α : ℝ) (h : 9 / 10 ≤ α) :
    selectedGenes twoProbabilities α = ∅ := by
  ext i
  fin_cases i <;> simp [twoProbabilities] <;> linarith

-- Equality at the cutoff is excluded, and the two denominators use separate groups.
example : selectedGenes twoProbabilities (1 / 5) = {0} :=
  selected_one _ le_rfl (by norm_num)

example : expectedFalseNegativeRate twoProbabilities 0 = none := by
  simp [expectedFalseNegativeRate, selected_two 0 (by norm_num)]

example : expectedFalseDiscoveryRate twoProbabilities 1 = none := by
  simp [expectedFalseDiscoveryRate, selected_none 1 (by norm_num)]

-- A finite collection can fail to admit any cutoff with defined, equal error rates.
example (α : ℝ) : ¬ EqualizesErrorRates twoProbabilities α := by
  rintro ⟨r, hD, hN⟩
  by_cases hlow : α < 1 / 5
  · simp [expectedFalseNegativeRate, selected_two α hlow] at hN
  by_cases hhigh : α < 9 / 10
  · have hs := selected_one α (le_of_not_gt hlow) hhigh
    have hc : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
    unfold expectedFalseDiscoveryRate at hD
    unfold expectedFalseNegativeRate at hN
    rw [hs] at hD hN
    simp [posteriorExpectedFDR, twoProbabilities] at hD
    simp [hc, twoProbabilities] at hN
    linarith
  · simp [expectedFalseDiscoveryRate, selected_none α (le_of_not_gt hhigh)] at hD

-- The median is taken after pairing the two normalization factors cell by cell.
-- The products are 2 and 12, not the product of the separate medians.
example : referenceScale (n := 1) ![1, 4] ![2, 3] = 7 := by
  have hp : List.ofFn (fun j : Fin 2 => ![(1 : ℝ), 4] j * ![(2 : ℝ), 3] j) = [2, 12] := by
    norm_num [List.ofFn_succ]
  have hs : (2 ::ₘ 12 ::ₘ (0 : Multiset ℝ)).sort (· ≤ ·) = [2, 12] := by
    rw [Multiset.sort_cons, Multiset.sort_cons] <;> norm_num
  rw [referenceScale, hp]
  change Multiset.midpointMedian (2 ::ₘ 12 ::ₘ (0 : Multiset ℝ)) = 7
  rw [Multiset.midpointMedian_eq_sorted, hs]
  norm_num

-- At this contour boundary, the strict upper-tail comparison does not hold.
example : varianceShare 2 1 1 = (4 / 7 : ℝ) := by norm_num [varianceShare]

example : dispersionContour 2 1 (4 / 7) = (1 : ℝ) := by norm_num [dispersionContour]
