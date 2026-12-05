/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AcyclicPartitionUnitWeightsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicPartitionUnitWeights

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.AcyclicPartition

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AcyclicPartitionInstance) :
    acyclicPartitionUnitWeightsDec (bitEncode i) = true ↔
      WellFormed i ∧ AcyclicPartitionFeasible i := by
  simp [acyclicPartitionUnitWeightsDec, bitDecode_bitEncode]

/-- Arcs `0 → 1` and `1 → 0` of cost `1` between two vertices of weight `1`; bounds `B` and
`K`. -/
private abbrev twoWay (B K : ℕ) : AcyclicPartitionInstance :=
  (2, [1, 1], [(0, 1, 1), (1, 0, 1)], B, K)

/-- `twoWay B K` has unit weights and costs and is well formed for positive bounds. -/
private theorem twoWay_wellFormed (B K : ℕ) (hB : 0 < B) (hK : 0 < K) :
    WellFormed (twoWay B K) :=
  ⟨⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    hB, hK⟩, by dsimp only; decide, by dsimp only; decide⟩

/-- With one block, no arc of the quotient digraph exists, so it has no cycle. -/
private theorem const_acyclic (i : AcyclicPartitionInstance) (b : ℕ) :
    ¬ Relation.TransGen (AcyclicPartition.quotientArc i fun _ => 0) b b := by
  intro h
  obtain ⟨c, ⟨hne, a, -, h1, h2⟩, -⟩ := Relation.TransGen.head'_iff.mp h
  exact hne (h1.symm.trans h2)

/-- One block of weight `2` holds both vertices and cuts no arc. -/
private theorem twoWay_two_feasible : AcyclicPartitionFeasible (twoWay 2 1) := by
  refine ⟨fun _ => 0, const_acyclic _, fun b => ?_, by decide⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · decide
  · rw [Finset.filter_false_of_mem fun v _ => by dsimp only; omega]
    simp

/-- Blocks of weight `1` separate the two vertices, and then the arcs `0 → 1` and `1 → 0` form
a cycle of the quotient digraph, whatever the cost bound. -/
private theorem twoWay_one_infeasible : ¬ AcyclicPartitionFeasible (twoWay 1 2) := by
  rintro ⟨p, hacyc, hB, -⟩
  by_cases h : p 0 = p 1
  · have hb := hB (p 0)
    rw [Finset.filter_true_of_mem fun v hv => by
      have : v < 2 := Finset.mem_range.mp hv
      interval_cases v
      · rfl
      · exact h.symm] at hb
    exact absurd hb (by decide)
  · exact hacyc (p 0) (Relation.TransGen.tail
      (Relation.TransGen.single ⟨h, (0, 1, 1), by simp, rfl, rfl⟩)
      ⟨Ne.symm h, (1, 0, 1), by simp, rfl, rfl⟩)

/-- The decision problem accepts the encoding of `twoWay 2 1`. -/
example : acyclicPartitionUnitWeightsDec (bitEncode (twoWay 2 1)) = true := by
  simp [acyclicPartitionUnitWeightsDec, bitDecode_bitEncode,
    twoWay_wellFormed 2 1 (by decide) (by decide), twoWay_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoWay 1 2`. -/
example : WellFormed (twoWay 1 2) ∧
    acyclicPartitionUnitWeightsDec (bitEncode (twoWay 1 2)) = false :=
  ⟨twoWay_wellFormed 1 2 (by decide) (by decide), by
    simp [acyclicPartitionUnitWeightsDec, bitDecode_bitEncode, twoWay_one_infeasible]⟩

/-- Malformed: a vertex of weight `2`. The parent accepts it and one block of weight `3` is
feasible; only the unit-weight clause rejects the instance. -/
example : AcyclicPartition.WellFormed ((2, [2, 1], [(0, 1, 1)], 3, 1) : AcyclicPartitionInstance) ∧
    AcyclicPartitionFeasible ((2, [2, 1], [(0, 1, 1)], 3, 1) : AcyclicPartitionInstance) ∧
    ¬ WellFormed ((2, [2, 1], [(0, 1, 1)], 3, 1) : AcyclicPartitionInstance) := by
  refine ⟨by unfold AcyclicPartition.WellFormed; decide,
    ⟨fun _ => 0, const_acyclic _, fun b => ?_, by decide⟩, fun h => absurd h.2.1 (by decide)⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · decide
  · rw [Finset.filter_false_of_mem fun v _ => by dsimp only; omega]
    simp

/-- Malformed: an arc of cost `2`. The parent accepts it; the unit-cost clause rejects it. -/
example : AcyclicPartition.WellFormed ((2, [1, 1], [(0, 1, 2)], 2, 1) : AcyclicPartitionInstance) ∧
    ¬ WellFormed ((2, [1, 1], [(0, 1, 2)], 2, 1) : AcyclicPartitionInstance) :=
  ⟨by unfold AcyclicPartition.WellFormed; decide, fun h => absurd h.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : acyclicPartitionUnitWeightsDec [true] = false := by
  have h : bitDecode (α := AcyclicPartitionInstance) [true] = none := rfl
  simp [acyclicPartitionUnitWeightsDec, h]

end MetaMathlibExt.Complexity.NPComplete.AcyclicPartitionUnitWeights
