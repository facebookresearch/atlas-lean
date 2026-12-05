/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AcyclicPartitionTreesDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicPartitionTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AcyclicPartition.AcyclicPartitionInstance) :
    acyclicPartitionTreesDec (bitEncode i) = true ↔
      WellFormed i ∧ AcyclicPartition.AcyclicPartitionFeasible i := by
  simp [acyclicPartitionTreesDec, bitDecode_bitEncode]

/-- One arc `0 → 1` of cost `2` between two vertices of weight `1`; bounds `B` and `K`. -/
private abbrev arc (B K : ℕ) : AcyclicPartition.AcyclicPartitionInstance :=
  (2, [1, 1], [(0, 1, 2)], B, K)

/-- With one block, no arc of the quotient digraph exists, so it has no cycle. -/
private theorem const_acyclic (i : AcyclicPartition.AcyclicPartitionInstance) (b : ℕ) :
    ¬ Relation.TransGen (AcyclicPartition.quotientArc i fun _ => 0) b b := by
  intro h
  obtain ⟨c, ⟨hne, a, -, h1, h2⟩, -⟩ := Relation.TransGen.head'_iff.mp h
  exact hne (h1.symm.trans h2)

/-- Both vertices in one block of weight `2`, cutting no arc. -/
private theorem arc_two_one_feasible : AcyclicPartition.AcyclicPartitionFeasible (arc 2 1) := by
  refine ⟨fun _ => 0, const_acyclic _, fun b => ?_, by decide⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · decide
  · rw [Finset.filter_false_of_mem fun v _ => by dsimp only; omega]
    simp

/-- Blocks of weight at most `1` separate the two vertices, and then the arc is cut at cost
`2 > 1`. -/
private theorem arc_one_one_infeasible : ¬ AcyclicPartition.AcyclicPartitionFeasible (arc 1 1) := by
  rintro ⟨p, -, hB, hK⟩
  by_cases h : p 0 = p 1
  · have hb := hB (p 0)
    rw [Finset.filter_true_of_mem fun v hv => by
      have : v < 2 := Finset.mem_range.mp hv
      interval_cases v
      · rfl
      · exact h.symm] at hb
    exact absurd hb (by decide)
  · simp [h] at hK

/-- The underlying graph of a single arc on two vertices is the complete graph on two
vertices. -/
private theorem arc_graph (B K : ℕ) : underlyingGraph (arc B K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 2 ([(0, 1, 2)].map fun a => (a.1, a.2.1)) = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `arc B K` is a well-formed tree instance for positive bounds. -/
private theorem arc_wellFormed (B K : ℕ) (hB : 0 < B) (hK : 0 < K) : WellFormed (arc B K) := by
  refine ⟨⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, hB, hK⟩, by dsimp only; decide, ?_⟩
  rw [arc_graph]
  exact ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩

/-- The decision problem accepts the encoding of `arc 2 1`. -/
example : acyclicPartitionTreesDec (bitEncode (arc 2 1)) = true := by
  simp [acyclicPartitionTreesDec, bitDecode_bitEncode, arc_wellFormed 2 1 (by decide) (by decide),
    arc_two_one_feasible]

/-- It rejects the encoding of the well-formed instance `arc 1 1`. -/
example : WellFormed (arc 1 1) ∧ acyclicPartitionTreesDec (bitEncode (arc 1 1)) = false :=
  ⟨arc_wellFormed 1 1 (by decide) (by decide), by
    simp [acyclicPartitionTreesDec, bitDecode_bitEncode, arc_one_one_infeasible]⟩

/-- Malformed: arcs in both directions between `0` and `1`. The parent accepts the instance, its
underlying graph is the single edge, a tree, and one block is feasible; only the clause against
opposite arcs rejects it. -/
example : AcyclicPartition.WellFormed
      ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], 2, 1) : AcyclicPartition.AcyclicPartitionInstance) ∧
    AcyclicPartition.AcyclicPartitionFeasible
      ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], 2, 1) : AcyclicPartition.AcyclicPartitionInstance) ∧
    ¬ WellFormed
      ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], 2, 1) : AcyclicPartition.AcyclicPartitionInstance) := by
  refine ⟨by unfold AcyclicPartition.WellFormed; decide,
    ⟨fun _ => 0, const_acyclic _, fun b => ?_, by decide⟩, fun h => absurd h.2.1 (by decide)⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · decide
  · rw [Finset.filter_false_of_mem fun v _ => by dsimp only; omega]
    simp

/-- Malformed: two vertices and no arc, so the underlying graph is disconnected, not a tree. -/
example : ¬ WellFormed ((2, [1, 1], [], 1, 1) : AcyclicPartition.AcyclicPartitionInstance) := by
  rintro ⟨-, -, hT⟩
  obtain ⟨w⟩ := hT.1.preconnected 0 1
  cases w with
  | cons h _ => simp [underlyingGraph, Cslib.Complexity.Karp.edgeGraph] at h

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : acyclicPartitionTreesDec [true] = false := by
  have h : bitDecode (α := AcyclicPartition.AcyclicPartitionInstance) [true] = none := rfl
  simp [acyclicPartitionTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.AcyclicPartitionTrees
