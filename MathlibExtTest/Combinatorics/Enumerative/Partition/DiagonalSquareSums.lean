/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences

open Finset YoungDiagram MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences

private def rows31 : YoungDiagram := ofRowLens [3, 1] (by decide)
private def rows211 : YoungDiagram := ofRowLens [2, 1, 1] (by decide)
private def rows0 : YoungDiagram := ofRowLens [] (by decide)

private def p31 : Nat.Partition 4 := rows31.toPartition (by decide)
private def p211 : Nat.Partition 4 := rows211.toPartition (by decide)
private def p0 : Nat.Partition 0 := rows0.toPartition (by decide)

private theorem rows31_transpose : rows31.transpose = rows211 := by
  apply YoungDiagram.ext
  decide

private theorem rows0_transpose : rows0.transpose = rows0 := by
  apply YoungDiagram.ext
  decide

private theorem rows31_lens : rows31.rowLens = [3, 1] :=
  rowLens_ofRowLens_eq_self (by simp +decide)

private theorem rows211_lens : rows211.rowLens = [2, 1, 1] :=
  rowLens_ofRowLens_eq_self (by simp +decide)

private theorem rows0_lens : rows0.rowLens = [] :=
  rowLens_ofRowLens_eq_self (by simp)

private theorem p31_parts : p31.parts = {3, 1} := by
  change (rows31.rowLens : Multiset ℕ) = _
  rw [rows31_lens]
  decide

private theorem p211_parts : p211.parts = {2, 1, 1} := by
  change (rows211.rowLens : Multiset ℕ) = _
  rw [rows211_lens]
  decide

private theorem p211_conjugate : conjugateParts p211.parts = {3, 1} := by
  have h := sort_conjugateParts_eq_rowLens_transpose p211
  have ht : rows211.transpose = rows31 := by rw [← rows31_transpose, transpose_transpose]
  rw [show ofPartition p211 = rows211 from ofPartition_toPartition _, ht, rows31_lens] at h
  rw [← Multiset.sort_eq (r := (· ≥ ·)) (conjugateParts p211.parts), h]
  decide

-- Compute each of the two square sums, without using the diagonal identity.
example : (p31.parts.map (· ^ 2)).sum = 10 ∧
    ((conjugateParts p31.parts).map (· ^ 2)).sum = 6 := by
  rw [p31_parts, conjugateParts_three_one]
  decide

example : (p211.parts.map (· ^ 2)).sum = 6 ∧
    ((conjugateParts p211.parts).map (· ^ 2)).sum = 10 := by
  rw [p211_conjugate, p211_parts]
  decide

private theorem diagonal_weight_of_rows {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) :
    (2 * ∑ k ∈ Icc 1 (2 * n), k * diagonalSequence (μ.toPartition h).parts k) =
      2 * ∑ k ∈ Icc 1 (2 * n), k * ((antidiagonal (k - 1)).filter (· ∈ μ)).card := by
  congr 1
  apply sum_congr rfl
  intro k hk
  have hpos := (mem_Icc.mp hk).1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [diagonalSequence_succ_eq_card, ofPartition_toPartition, Nat.succ_sub_one]

-- Both shapes have the same positive-index diagonal counts throughout the sum's range.
example : (List.range 8).map (fun k => diagonalSequence p31.parts (k + 1)) =
    [1, 2, 1, 0, 0, 0, 0, 0] ∧
    (List.range 8).map (fun k => diagonalSequence p211.parts (k + 1)) =
      [1, 2, 1, 0, 0, 0, 0, 0] := by
  rw [show p31 = rows31.toPartition _ from rfl, show p211 = rows211.toPartition _ from rfl]
  simp_rw [diagonalSequence_succ_eq_card, ofPartition_toPartition]
  decide

-- Compute the weighted totals independently of the row and column sums.
example : (2 * ∑ k ∈ Icc 1 8, k * diagonalSequence p31.parts k) = 16 := by
  have h := diagonal_weight_of_rows rows31 (n := 4) (by decide)
  change (2 * ∑ k ∈ Icc 1 8, k * diagonalSequence p31.parts k) = _ at h
  rw [h]
  decide

example : (2 * ∑ k ∈ Icc 1 8, k * diagonalSequence p211.parts k) = 16 := by
  have h := diagonal_weight_of_rows rows211 (n := 4) (by decide)
  change (2 * ∑ k ∈ Icc 1 8, k * diagonalSequence p211.parts k) = _ at h
  rw [h]
  decide

example : (p31.parts.map (· ^ 2)).sum + ((conjugateParts p31.parts).map (· ^ 2)).sum =
    (p211.parts.map (· ^ 2)).sum + ((conjugateParts p211.parts).map (· ^ 2)).sum := by
  rw [p31_parts, conjugateParts_three_one, p211_conjugate, p211_parts]
  decide

example : (p0.parts.map (· ^ 2)).sum + ((conjugateParts p0.parts).map (· ^ 2)).sum = 0 ∧
    (2 * ∑ k ∈ Icc 1 0, k * diagonalSequence p0.parts k) = 0 := by
  have hc := sort_conjugateParts_eq_rowLens_transpose p0
  rw [show ofPartition p0 = rows0 from ofPartition_toPartition _, rows0_transpose, rows0_lens] at hc
  have hp : p0.parts = 0 := by
    change (rows0.rowLens : Multiset ℕ) = _
    rw [rows0_lens]
    rfl
  have hz : conjugateParts p0.parts = 0 := by
    rw [← Multiset.sort_eq (r := (· ≥ ·)) (conjugateParts p0.parts), hc]
    rfl
  rw [hz, hp]
  simp

example : (p31.parts.map (· ^ 2)).sum + ((conjugateParts p31.parts).map (· ^ 2)).sum =
    2 * ∑ k ∈ Icc 1 8, k * diagonalSequence p31.parts k :=
  (sum_sq_add_sum_sq_conjugate_eq p31).1
