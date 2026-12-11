/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsDefs
import Mathlib.Logic.Equiv.Fin.Rotate

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoHamiltonianSubgraphsInstance) :
    partitionIntoHamiltonianSubgraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoHamiltonianSubgraphsFeasible i := by
  simp [partitionIntoHamiltonianSubgraphsDec, bitDecode_bitEncode]

/-- The directed triangle `0 → 1 → 2 → 0`. -/
private abbrev dtri : PartitionIntoHamiltonianSubgraphsInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- Rotating `0 ↦ 1 ↦ 2 ↦ 0` follows the arcs of the directed triangle, in one cycle of length
`3`. -/
private theorem dtri_feasible : PartitionIntoHamiltonianSubgraphsFeasible dtri :=
  ⟨finRotate 3, by
    show ∀ v : Fin 3, ((v : ℕ), ((finRotate 3 v : Fin 3) : ℕ)) ∈ ([(0, 1), (1, 2), (2,
        0)] : List (ℕ × ℕ)) ∧
      finRotate 3 v ≠ v ∧ finRotate 3 (finRotate 3 v) ≠ v
    decide⟩

/-- The directed triangle is one directed Hamiltonian cycle: accepted. -/
example : partitionIntoHamiltonianSubgraphsDec (bitEncode dtri) = true := by
  have hw : WellFormed dtri := by unfold WellFormed; decide
  simp [partitionIntoHamiltonianSubgraphsDec, bitDecode_bitEncode, hw, dtri_feasible]

/-- Two vertices support only cycles of length `2`, which are excluded: the arcs `0 → 1` and
`1 → 0` are well formed, but rejected. -/
example : WellFormed ((2, [(0, 1), (1, 0)]) : PartitionIntoHamiltonianSubgraphsInstance) ∧
    partitionIntoHamiltonianSubgraphsDec
      (bitEncode ((2, [(0, 1), (1, 0)]) : PartitionIntoHamiltonianSubgraphsInstance)) = false := by
  have h : ¬ PartitionIntoHamiltonianSubgraphsFeasible
      ((2, [(0, 1), (1, 0)]) : PartitionIntoHamiltonianSubgraphsInstance) := by
    rintro ⟨σ, hσ⟩
    have h0 := (hσ 0).2.1
    have h1 := (hσ 1).2.1
    have h00 := (hσ 0).2.2
    have e0 : σ 0 = 1 := by revert h0; generalize σ 0 = a; revert a; decide
    have e1 : σ 1 = 0 := by revert h1; generalize σ 1 = a; revert a; decide
    rw [e0, e1] at h00
    exact h00 rfl
  exact ⟨by unfold WellFormed; decide,
    by simp [partitionIntoHamiltonianSubgraphsDec, bitDecode_bitEncode, h]⟩

/-- Direction matters: in the transitive triangle `0 → 1`, `1 → 2`, `0 → 2` no arc leaves `2`,
so no cycle covers it. -/
example : ¬ PartitionIntoHamiltonianSubgraphsFeasible
    ((3, [(0, 1), (1, 2), (0, 2)]) : PartitionIntoHamiltonianSubgraphsInstance) := by
  rintro ⟨σ, hσ⟩
  have h := (hσ 2).1
  revert h
  generalize σ 2 = a
  revert a
  show ∀ a : Fin 3, ((2 : ℕ), (a : ℕ)) ∈ ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ)) → False
  decide

/-- The reverse orientation `0 → 2 → 1 → 0` is also one cycle. -/
example : PartitionIntoHamiltonianSubgraphsFeasible
    ((3, [(1, 0), (2, 1), (0, 2)]) : PartitionIntoHamiltonianSubgraphsInstance) :=
  ⟨(finRotate 3).symm, by
    show ∀ v : Fin 3, ((v : ℕ), (((finRotate 3).symm v : Fin 3) : ℕ)) ∈ ([(1, 0), (2, 1), (0,
        2)] : List (ℕ × ℕ)) ∧
      (finRotate 3).symm v ≠ v ∧ (finRotate 3).symm ((finRotate 3).symm v) ≠ v
    decide⟩

/-- A repeated arc is malformed, although the triangle is still one cycle. -/
example : PartitionIntoHamiltonianSubgraphsFeasible
      ((3, [(0, 1), (0, 1), (1, 2), (2, 0)]) : PartitionIntoHamiltonianSubgraphsInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (0, 1), (1, 2), (2,
        0)]) : PartitionIntoHamiltonianSubgraphsInstance) :=
  ⟨⟨finRotate 3, by
    show ∀ v : Fin 3, ((v : ℕ), ((finRotate 3 v : Fin 3) : ℕ)) ∈ ([(0, 1), (0, 1), (1, 2), (2,
        0)] : List (ℕ × ℕ)) ∧
      finRotate 3 v ≠ v ∧ finRotate 3 (finRotate 3 v) ≠ v
    decide⟩, by unfold WellFormed; decide⟩

/-- A loop is malformed. -/
example : ¬ WellFormed ((1, [(0, 0)]) : PartitionIntoHamiltonianSubgraphsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoHamiltonianSubgraphsDec [true] = false := by
  have h : bitDecode (α := PartitionIntoHamiltonianSubgraphsInstance) [true] = none := rfl
  simp [partitionIntoHamiltonianSubgraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs
