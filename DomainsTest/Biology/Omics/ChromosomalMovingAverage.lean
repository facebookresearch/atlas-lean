/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ChromosomalMovingAverage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Domains.Biology.Omics.ChromosomalMovingAverage Finset

private def chromosome : Fin 5 → ℝ := ![1, 3, 8, -2, 5]

-- Odd-width windows are centered; neither endpoint gets a shortened average.
example : ¬FullWindow 5 3 0 ∧ ¬FullWindow 5 3 4 := by decide

example : movingAverage chromosome (show FullWindow 5 3 1 by decide) = 4 ∧
    movingAverage chromosome (show FullWindow 5 3 2 by decide) = 3 ∧
    movingAverage chromosome (show FullWindow 5 3 3 by decide) = 11 / 3 := by
  norm_num [movingAverage_eq_sum_div, Fin.sum_univ_succ, windowIndex, leftRadius, chromosome]

-- The entering gene is −2 and the leaving gene is 1: the profile drops by exactly one.
example : movingAverage chromosome (show FullWindow 5 3 2 by decide) -
    movingAverage chromosome (show FullWindow 5 3 1 by decide) = -1 := by
  rw [movingAverage_slide chromosome (show FullWindow 5 3 1 by decide)]
  norm_num [windowIndex, leftRadius, chromosome]

-- Width four looks one gene left and two right, not the other way round.
example : movingAverage chromosome (show FullWindow 5 4 1 by decide) = 5 / 2 ∧
    movingAverage chromosome (show FullWindow 5 4 2 by decide) = 7 / 2 ∧ ¬FullWindow 5 4 3 := by
  refine ⟨?_, ?_, by decide⟩ <;>
    norm_num [movingAverage_eq_sum_div, Fin.sum_univ_succ, windowIndex, leftRadius, chromosome]

-- First and last admissible centers for the published width on 151 retained genes.
example : ¬FullWindow 151 150 73 ∧ FullWindow 151 150 74 ∧ FullWindow 151 150 75 ∧
    ¬FullWindow 151 150 76 := by decide

example : movingAverage chromosome (show FullWindow 5 1 4 by decide) = 5 := by
  norm_num [movingAverage_eq_sum_div, Fin.sum_univ_succ, windowIndex, leftRadius, chromosome]

example : (∀ t : Fin 5, ¬FullWindow 5 6 t.val) ∧ ¬FullWindow 5 0 0 := by decide

-- Two normal samples. Only the gene with reference expression (2,6) varies;
-- the other gene has expression 7 in both samples and must never occupy a window rank.
private def reference : Bool → Fin 2 → ℝ
  | false => fun _ ↦ 7
  | true => ![2, 6]

private theorem ref_sd : referenceSD (reference true) = 2 := by
  norm_num [referenceSD, panelVariance, recenter, expect_eq_sum_div_card, Fin.sum_univ_succ,
    reference, Real.sqrt_eq_iff_mul_self_eq]

private def retained : RetainedGene reference := ⟨true, by rw [ref_sd]; norm_num⟩

example : ¬∃ g : RetainedGene reference, g.val = false := by
  rintro ⟨⟨b, hb⟩, rfl⟩
  simp [reference] at hb

-- Query expression 8 is two reference standard deviations above the normal mean of 4.
example : zScore reference (fun _ ↦ 8) retained = 2 := by
  simp only [zScore, retained, ref_sd]
  norm_num [expect_eq_sum_div_card, Fin.sum_univ_succ, reference]

-- The reference observations themselves standardize to -1 and +1.
example : zScore reference (fun g ↦ reference g 0) retained = -1 ∧
    zScore reference (fun g ↦ reference g 1) retained = 1 := by
  simp only [zScore, retained, ref_sd]
  norm_num [expect_eq_sum_div_card, Fin.sum_univ_succ, reference]

-- Four equally weighted samples give the four sign pairs. The two columns are uncorrelated
-- and have population variance one; the raw width-two profile has variance one half.
private def signs : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]

example : panelVariance (fun r ↦ signs r 0) = 1 ∧ panelVariance (fun r ↦ signs r 1) = 1 ∧
    (univ.expect fun r ↦ signs r 0 * signs r 1) = 0 ∧
    panelVariance (fun r ↦ movingAverage (signs r) (show FullWindow 2 2 0 by decide)) = 1 / 2 := by
  norm_num [panelVariance, recenter, movingAverage_eq_sum_div, expect_eq_sum_div_card,
    Fin.sum_univ_succ, windowIndex, leftRadius, signs]

-- Each of two chromosomes has just one full width-two window. Their raw averages are 2 and 6.
-- Centering per chromosome would give (0,0); the cell-wide mean is 4, giving (−2,2).
private def pairPos (c : Bool) : ProfilePosition (fun _ : Bool ↦ 2) 2 :=
  ⟨c, 0, show FullWindow 2 2 0 by decide⟩

private def twoChromosomes (c : Bool) : Fin 2 → ℝ := if c then ![5, 7] else ![1, 3]

private theorem centered_twoChromosomes : centeredProfile twoChromosomes (pairPos false) = -2 ∧
    centeredProfile twoChromosomes (pairPos true) = 2 := by
  have hall : (univ : Finset (ProfilePosition (fun _ : Bool ↦ 2) 2)) =
      {pairPos false, pairPos true} := by decide
  have hne : pairPos false ≠ pairPos true := by decide
  norm_num [centeredProfile, recenter, expect_eq_sum_div_card, hall, hne, movingAverage_eq_sum_div,
    Fin.sum_univ_succ, pairPos, twoChromosomes, windowIndex, leftRadius]
  change ((1 + 3 : ℝ) / 2 - 4 = -2) ∧ ((5 + 7 : ℝ) / 2 - 4 = 2)
  norm_num

-- End-to-end: the normal panel for every gene is (2,6); raw expression is 4 + 2z.
-- The positive reference SD makes all four genes admissible in the supplied genomic order.
private abbrev Rank := (c : Bool) × Fin ((fun _ : Bool ↦ 2) c)

private def panel (_ : Rank) : Fin 2 → ℝ := reference true

private def geneOrder : Rank ≃ RetainedGene panel where
  toFun g := ⟨g, by change 0 < referenceSD (reference true); rw [ref_sd]; norm_num⟩
  invFun g := g.val
  left_inv _ := rfl
  right_inv _ := rfl

example : chromosomalExpressionProfile panel (fun g ↦ 4 + 2 * twoChromosomes g.1 g.2)
    geneOrder (pairPos false) = -2 := by
  have he (c : Bool) (i : Fin 2) :
      zScore panel (fun g ↦ 4 + 2 * twoChromosomes g.1 g.2) (geneOrder ⟨c, i⟩) =
        twoChromosomes c i := by
    change (4 + 2 * twoChromosomes c i - univ.expect (reference true)) /
      referenceSD (reference true) = _
    rw [ref_sd]
    norm_num [reference, expect_eq_sum_div_card, Fin.sum_univ_succ]
  simpa only [chromosomalExpressionProfile, he] using centered_twoChromosomes.1
