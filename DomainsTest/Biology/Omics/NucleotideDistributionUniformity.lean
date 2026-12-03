/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.NucleotideDistributionUniformity
import Mathlib.Tactic.NormNum

open Finset
open Domains.Biology.Omics.NucleotideDistributionUniformity
open Domains.Biology.Omics.NucleotideDistributionUniformity.distributionUniformity

-- Letters as nucleotides, numbered `0 = A`, `1 = C`, `2 = G`, `3 = T`.
private def ofChar : Char → Fin 4
  | 'A' => 0 | 'C' => 1 | 'G' => 2 | _ => 3

/-! ### The example of the source's Fig. 1 -/

-- The artificial 80 bp sequence of the source's Fig. 1, which holds 16 approximate copies of
-- `ATCGG`.
private def fig1Word : List (Fin 4) :=
  ("ATTGAACCCGGTGCGAACACATCTCCACTCATCGAAGCGCGTCGGATCAGGTCAGATCGGATCTGATCGGAACGGCTGCG").toList.map
    ofChar

private lemma fig1Word_length : fig1Word.length = 80 := by decide

private def fig1 : Fin 80 → Fin 4 := fun k => fig1Word.get (k.cast fig1Word_length.symm)

-- The CD matrix of period `5`, with rows `A, C, G, T`: the matrix of Fig. 1, which lists its rows
-- in the order `G, C, A, T`.
private lemma cdMatrix_fig1 :
    cdMatrix fig1 5 =
      ![![11, 3, 0, 3, 2], ![2, 1, 13, 3, 4], ![3, 1, 2, 7, 10], ![0, 11, 1, 3, 0]] := by
  decide

-- The consensus repeat unit is `ATCGG`, as in the source.
example : IsConsensus fig1 5 ![0, 3, 1, 2, 2] := by
  unfold IsConsensus
  rw [cdMatrix_fig1]
  decide

-- The perfect level is `52 / 80 = 65%`, as in the source: 52 positions match `ATCGG`.
example : perfectLevel fig1 5 = 13 / 20 := by
  have h : (∑ j, univ.sup fun α => cdMatrix fig1 5 α j) = 52 := by
    rw [cdMatrix_fig1]
    decide
  rw [perfectLevel, h]
  norm_num

example : #{k : Fin 80 | ∃ j : Fin 5, (k : ℕ) % 5 = j ∧ fig1 k = ![0, 3, 1, 2, 2] j} = 52 := by
  decide

-- Column `1` (the source's first column) has the five mismatches `C, C, G, G, G` against `A`.
example : #{k : Fin 80 | (k : ℕ) % 5 = 0 ∧ fig1 k ≠ 0} = 5 := by
  decide

-- `DU(5) = 316`, so `NDU(5) = 79 / 20`, below `(3/4) CP(5) = 12`.
example : distributionUniformity fig1 5 = 316 := by
  rw [distributionUniformity, cdMatrix_fig1]
  norm_num [Fin.sum_univ_succ]

example : normalized fig1 5 = 79 / 20 := by
  rw [normalized, distributionUniformity, cdMatrix_fig1]
  norm_num [Fin.sum_univ_succ]

example : copyNumber 80 5 = 16 := by
  norm_num [copyNumber]

/-! ### A perfect tandem repeat attains the bound -/

private def acgWord : List (Fin 4) := "ACGACGACG".toList.map ofChar

private lemma acgWord_length : acgWord.length = 9 := by decide

-- The sequence `ACGACGACG`, three copies of `ACG`.
private def acg : Fin 9 → Fin 4 := fun k => acgWord.get (k.cast acgWord_length.symm)

-- `acg` is a perfect tandem repeat of `ACG`, so by `distributionUniformity_spec` it attains
-- `NDU(3) = (3/4) CP(3)` and has `PR(3) = 1`.
example : normalized acg 3 = 3 / 4 * copyNumber 9 3 ∧ perfectLevel acg 3 = 1 := by
  have h := (((distributionUniformity_spec acg (by norm_num : 0 < 3)).2.2 (by norm_num)).2
    (by norm_num)).2
  have hw : ∃ w : Fin 3 → Fin 4, ∀ (k : Fin 9) (j : Fin 3), (k : ℕ) % 3 = j → acg k = w j :=
    ⟨![0, 1, 2], by decide⟩
  exact ⟨(h.out 1 3).2 hw, (h.out 4 3).2 hw⟩

example : normalized acg 3 = 9 / 4 := by
  have h : cdMatrix acg 3 = ![![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![0, 0, 0]] := by decide
  rw [normalized, distributionUniformity, h]
  norm_num [Fin.sum_univ_succ]

/-! ### Without `p ∣ n` the bound can fail -/

-- The sequence `AAA` at period `2 ≤ 3`: `DU(2) = 31/8` exceeds `3n²/(4p) = 27/8`, the top of the
-- source's range, and `NDU(2) = 31/24 > 9/8 = (3/4) CP(2)`.
private lemma cdMatrix_aaa :
    cdMatrix (fun _ : Fin 3 => (0 : Fin 4)) 2 = ![![2, 1], ![0, 0], ![0, 0], ![0, 0]] := by
  decide

example : distributionUniformity (fun _ : Fin 3 => (0 : Fin 4)) 2 = 31 / 8 := by
  rw [distributionUniformity, cdMatrix_aaa]
  norm_num [Fin.sum_univ_succ]

example : normalized (fun _ : Fin 3 => (0 : Fin 4)) 2 = 31 / 24 := by
  rw [normalized, distributionUniformity, cdMatrix_aaa]
  norm_num [Fin.sum_univ_succ]

example : 3 / 4 * copyNumber 3 2 < normalized (fun _ : Fin 3 => (0 : Fin 4)) 2 := by
  rw [normalized, distributionUniformity, cdMatrix_aaa, copyNumber]
  norm_num [Fin.sum_univ_succ]

-- The one-letter sequence `A` at period `2`: `NDU(2) = 7/8 > 3/8 = (3/4) CP(2)`.
example : 3 / 4 * copyNumber 1 2 < normalized (fun _ : Fin 1 => (0 : Fin 4)) 2 := by
  have h : cdMatrix (fun _ : Fin 1 => (0 : Fin 4)) 2 = ![![1, 0], ![0, 0], ![0, 0], ![0, 0]] := by
    decide
  rw [normalized, distributionUniformity, h, copyNumber]
  norm_num [Fin.sum_univ_succ]
