/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Tests for splitting sets with bounded representation counts

`MathlibExtTest.NumberTheory.BoundedRepresentationPartitionErdosProblem328.six_representations`
checks a sharp bound of six ordered representations arising from the edges on four vertices.
`MathlibExtTest.NumberTheory.BoundedRepresentationPartitionErdosProblem328.diagonal_representation`
checks a repeated summand in the same set.
`MathlibExtTest.NumberTheory.BoundedRepresentationPartitionErdosProblem328.two_part_obstruction`
derives a two-part obstruction from
[`MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted.boundedRepresentationPartition_refuted`](https://www.erdosproblems.com/328).
-/

namespace MathlibExtTest.NumberTheory.BoundedRepresentationPartitionErdosProblem328

open MathlibExt.NumberTheory.BoundedRepresentationPartitionErdosProblem328Wanted

/-- The edge numbers in
`MathlibExtTest.NumberTheory.BoundedRepresentationPartitionErdosProblem328.six_representations`
satisfy the uniform bound six and attain it at forty, including both orders of each distinct
pair. -/
theorem six_representations :
    (∀ n, sumRepCount ({4, 10, 28, 12, 30, 36} : Set ℕ) n ≤ 6) ∧
      sumRepCount ({4, 10, 28, 12, 30, 36} : Set ℕ) 40 = 6 := by
  classical
  constructor
  · intro n
    unfold sumRepCount
    apply le_trans (Finset.card_le_card (t := {4, 10, 28, 12, 30, 36}) ?_) (by decide)
    intro a ha
    simp only [Finset.mem_filter] at ha
    simpa using ha.2.1
  · norm_num [sumRepCount, Finset.range_add_one, Finset.filter_insert]

/--
`MathlibExtTest.NumberTheory.BoundedRepresentationPartitionErdosProblem328.diagonal_representation`
counts the repeated summand four once in the same nonempty edge set. -/
theorem diagonal_representation : sumRepCount ({4, 10, 28, 12, 30, 36} : Set ℕ) 8 = 1 := by
  norm_num [sumRepCount, Finset.range_add_one, Finset.filter_insert]

/-- `MathlibExtTest.NumberTheory.BoundedRepresentationPartitionErdosProblem328.two_part_obstruction`
exhibits an integer bound at least three and a set satisfying that bound for which every
partition into two disjoint sets retains a representation count at least the bound. -/
theorem two_part_obstruction :
    ∃ C : ℕ, 3 ≤ C ∧ ∃ A : Set ℕ, (∀ n, sumRepCount A n ≤ C) ∧
      ∀ B D : Set ℕ, B ∪ D = A → Disjoint B D →
        (∃ n, C ≤ sumRepCount B n) ∨ (∃ n, C ≤ sumRepCount D n) := by
  classical
  have h := boundedRepresentationPartition_refuted
  unfold boundedRepresentationPartition at h
  push Not at h
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨A, hA, h⟩ := h 2
  refine ⟨C, hC, A, hA, ?_⟩
  intro B D hBD hdis
  let P : Fin 2 → Set ℕ := fun i => if i = 0 then B else D
  have hP : (⋃ i, P i) = A := by
    have he : (⋃ i, P i) = B ∪ D := by
      ext x
      simp [P, Fin.exists_fin_two]
    rw [he, hBD]
  have hp : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P, disjoint_comm]
  simpa [P, Fin.exists_fin_two] using h P hP hp

end MathlibExtTest.NumberTheory.BoundedRepresentationPartitionErdosProblem328
