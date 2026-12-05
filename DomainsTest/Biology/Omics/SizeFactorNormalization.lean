/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SizeFactorNormalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset Domains.Biology.Omics.SizeFactorNormalization

/-! ### Count depths and the 5% filter -/

-- Two cells and three genes: depths 40 and 20.
private def counts : Fin 2 → Fin 3 → ℕ := ![![1, 0, 39], ![19, 1, 0]]

example : (sizeFactorNormalization counts).depth 0 = 40 := by decide
example : (sizeFactorNormalization counts).depth 1 = 20 := by decide

-- Gene 0 carries 19 of the 20 counts of cell 1, gene 2 carries 39 of the 40 counts of cell 0,
-- and gene 1 carries exactly 5% (1 of 20) of the counts of cell 1: the filter keeps none.
example : (sizeFactorNormalization counts).retainedGenes = ∅ := by decide

-- The boundary: a count of exactly 5% of the depth is not retained.
example :
    ¬ ∀ i, ((counts i 1 : ℕ) : ℝ) < 0.05 * ((sizeFactorNormalization counts).depth i : ℝ) := by
  rw [← mem_retainedGenes_iff]
  decide

-- Twenty-one genes, one of them dominant in both cells: the other twenty are retained.
private def wide : Fin 2 → Fin 21 → ℕ := fun i j => if j = 0 then 50 * (i + 1) else 1

example : (sizeFactorNormalization wide).retainedGenes = univ.erase 0 := by decide

example : (sizeFactorNormalization wide).retainedDepth 1 = 20 := by decide

-- A cell with no counts empties the retained set, whatever the other cells hold.
private def withEmptyCell : Fin 2 → Fin 21 → ℕ := fun i _ => if i = 0 then 0 else 1

example : (sizeFactorNormalization withEmptyCell).retainedGenes = ∅ := by decide

/-! ### Size factors, normalization and the log transform -/

example : 0 < (sizeFactorNormalization counts).countDepthSizeFactor (10 ^ 6) 0 :=
  (countDepthSizeFactor_pos_iff counts (by norm_num) 0).mpr (by decide)

-- Counts per million: the normalized row sums to `10⁶`.
example :
    ∑ j, (sizeFactorNormalization counts).normalize
      ((sizeFactorNormalization counts).countDepthSizeFactor (10 ^ 6)) 1 j = 10 ^ 6 :=
  sum_normalize_countDepthSizeFactor counts (by norm_num) (by decide)

example : (sizeFactorNormalization counts).normalize
    ((sizeFactorNormalization counts).countDepthSizeFactor (10 ^ 6)) 1 0 = 950000 := by
  simp only [normalize_apply, countDepthSizeFactor_apply, depth_apply, counts]
  norm_num [Fin.sum_univ_succ]

-- The filtered size factor of a cell vanishes when no counts are retained.
example : (sizeFactorNormalization counts).filteredSizeFactor 1 0 = 0 := by
  simp only [filteredSizeFactor_apply, retainedDepth_apply]
  rw [show retainedGenes counts = ∅ by decide]
  simp

example : 0 < (sizeFactorNormalization counts).medianDepth :=
  medianDepth_pos counts (by norm_num) (by decide)

-- The zero count of gene 1 in cell 0 stays zero after scaling by any positive size factors and
-- after the log transform; the nonzero count of gene 0 does not.
example (s : Fin 2 → ℝ) (hs : ∀ i, 0 < s i) :
    (sizeFactorNormalization counts).logTransform
      ((sizeFactorNormalization counts).normalize s) 0 1 = 0 :=
  (logTransform_normalize_eq_zero_iff counts hs 0 1).mpr (by decide)

example (s : Fin 2 → ℝ) (hs : ∀ i, 0 < s i) :
    (sizeFactorNormalization counts).logTransform
      ((sizeFactorNormalization counts).normalize s) 0 0 ≠ 0 :=
  fun h => absurd ((logTransform_normalize_eq_zero_iff counts hs 0 0).mp h) (by decide)

-- With unit size factors, gene 0 has normalized values 1 and 19, and the difference of the
-- log-transformed values is `log (2 / 20)`.
example :
    (sizeFactorNormalization counts).logTransform
        ((sizeFactorNormalization counts).normalize 1) 0 0 -
      (sizeFactorNormalization counts).logTransform
        ((sizeFactorNormalization counts).normalize 1) 1 0 = Real.log (2 / 20) := by
  rw [logTransform_normalize_sub counts (s := 1) (fun _ => one_pos)]
  norm_num [counts]

/-! ### Pooling-based estimation on expected counts -/

-- Two cells with biases 1 and 2, unit adjustment factors, and three genes: genes 0 and 1 are
-- not differentially expressed, gene 2 is silent in cell 0 only. The two singleton pools
-- determine a vector. The unique least-squares fit is `θ / c` with `c = (1 + 2) / 2`.
private def θ : Fin 2 → ℝ := ![1, 2]
private def μ : Fin 2 → Fin 3 → ℝ := ![![1, 3, 0], ![1, 3, 5]]

example :
    poolFits (fun i j => θ i * μ i j) 1 {{0}, {1}} = {![2 / 3, 4 / 3]} := by
  rw [poolFits_expected (t := 1) (fun _ => one_pos)]
  · congr 1
    funext i
    fin_cases i <;> norm_num [θ, Fin.sum_univ_succ]
  · intro j
    fin_cases j
    · exact ⟨0, by norm_num [μ]⟩
    · exact ⟨0, by norm_num [μ]⟩
    · exact ⟨1, by norm_num [μ]⟩
  · have hsub : (univ.filter fun j : Fin 3 => ∃ i i', μ i j ≠ μ i' j) ⊆ {2} := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      obtain ⟨i, i', hne⟩ := hj
      fin_cases j <;> fin_cases i <;> fin_cases i' <;> simp_all [μ]
    have := card_le_card hsub
    simp only [card_singleton] at this
    omega
  · intro a ha
    funext i
    fin_cases i
    · simpa using ha {0} (by simp)
    · simpa using ha {1} (by simp)
