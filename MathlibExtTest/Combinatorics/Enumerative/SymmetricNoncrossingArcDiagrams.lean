/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagrams
import MathlibExt.Combinatorics.NoncrossingPartition.Operations
import Mathlib.Data.Fin.VecNotation

/-! # Symmetric noncrossing arc diagrams on small numbers of nodes -/

open NoncrossingPartition

namespace MathlibExtTest.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagrams

/-- The partition of `{0, …, 4}` whose points have the same label exactly when they share a
block. -/
private def ofLabels (f : Fin 5 → ℕ) [DecidableRel (Setoid.ker f)]
    (h : IsNoncrossing (Finpartition.ofSetoid (Setoid.ker f))) : NoncrossingPartition 5 :=
  ⟨Finpartition.ofSetoid (Setoid.ker f), h⟩

/-- Labels of the arcs `(0, 4)` and `(1, 3)`: the involution `54321` of Gil and Lopez. -/
private def nested : Fin 5 → ℕ := ![0, 1, 2, 1, 0]

/-- Labels of the single arc `(0, 2)`: the involution `32145` of Gil and Lopez. -/
private def leftArc : Fin 5 → ℕ := ![0, 1, 0, 3, 4]

/-- Labels of the block `{0, 2, 4}`, two arcs `(0, 2)` and `(2, 4)` sharing the node `2`. -/
private def chain : Fin 5 → ℕ := ![0, 1, 0, 3, 0]

/-- Labels of the block `{3, 4}`, an arc between adjacent nodes. -/
private def short : Fin 5 → ℕ := ![0, 1, 2, 3, 3]

private instance : DecidableRel (Setoid.ker nested) := fun a b =>
  inferInstanceAs (Decidable (nested a = nested b))

private instance : DecidableRel (Setoid.ker leftArc) := fun a b =>
  inferInstanceAs (Decidable (leftArc a = leftArc b))

private instance : DecidableRel (Setoid.ker chain) := fun a b =>
  inferInstanceAs (Decidable (chain a = chain b))

private instance : DecidableRel (Setoid.ker short) := fun a b =>
  inferInstanceAs (Decidable (short a = short b))

/-- The arcs `(0, 4)` and `(1, 3)` on five nodes form a symmetric simple RNA secondary
structure (non-vacuity). -/
example : (ofLabels nested (by decide +kernel)).IsMatching ∧
    (ofLabels nested (by decide +kernel)).SeparatesAdjacent ∧
    (ofLabels nested (by decide +kernel)).IsSymmetric := by
  decide +kernel

/-- The single arc `(0, 2)` on five nodes is a simple RNA secondary structure that is not
symmetric: its mirror image is the arc `(2, 4)`. -/
example : (ofLabels leftArc (by decide +kernel)).IsMatching ∧
    (ofLabels leftArc (by decide +kernel)).SeparatesAdjacent ∧
    ¬ (ofLabels leftArc (by decide +kernel)).IsSymmetric := by
  decide +kernel

/-- The block `{0, 2, 4}` is a symmetric arc diagram of Motzkin type that is not a simple RNA
secondary structure, as the node `2` lies on two arcs. -/
example : (ofLabels chain (by decide +kernel)).SeparatesAdjacent ∧
    (ofLabels chain (by decide +kernel)).IsSymmetric ∧
    ¬ (ofLabels chain (by decide +kernel)).IsMatching := by
  decide +kernel

/-- An arc between the adjacent nodes `3` and `4` is excluded from both families. -/
example : ¬ (ofLabels short (by decide +kernel)).SeparatesAdjacent := by
  decide +kernel

/-- The diagram with no arcs is a symmetric simple RNA secondary structure on every number of
nodes. -/
private theorem discrete_spec (n : ℕ) : (discrete n).IsMatching ∧ (discrete n).SeparatesAdjacent ∧
    (discrete n).IsSymmetric := by
  refine ⟨fun i => by simp [block_discrete], fun i j h => ?_, fun i j => by
    simp [block_discrete]⟩
  rw [block_discrete, Finset.mem_singleton]
  rintro rfl
  omega

/-- On every number of nodes all four counts are positive, as the diagram with no arcs is counted
by each of them. -/
example (n : ℕ) : 0 < secondaryStructureCount n ∧ 0 < symmetricSecondaryStructureCount n ∧
    0 < motzkinDiagramCount n ∧ 0 < symmetricMotzkinDiagramCount n := by
  obtain ⟨h₁, h₂, h₃⟩ := discrete_spec n
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Finset.card_pos.2 ⟨discrete n, by simp [h₁, h₂, h₃]⟩

/-- On at most three nodes the counts are `S_n = 1, 1, 1, 2`, `R_n = 1, 1, 1, 2`,
`M_n = 1, 1, 1, 2` and `L_n = 1, 1, 1, 2` for `n = 0, 1, 2, 3`: the only arc is `(0, 2)` on three
nodes, and it is symmetric. -/
example : (List.range 4).map secondaryStructureCount = [1, 1, 1, 2] ∧
    (List.range 4).map symmetricSecondaryStructureCount = [1, 1, 1, 2] ∧
    (List.range 4).map motzkinDiagramCount = [1, 1, 1, 2] ∧
    (List.range 4).map symmetricMotzkinDiagramCount = [1, 1, 1, 2] := by
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagrams
