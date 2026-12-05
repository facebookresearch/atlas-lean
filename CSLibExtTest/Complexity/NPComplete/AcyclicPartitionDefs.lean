/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AcyclicPartitionDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicPartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AcyclicPartitionInstance) :
    acyclicPartitionDec (bitEncode i) = true ↔ WellFormed i ∧ AcyclicPartitionFeasible i := by
  simp [acyclicPartitionDec, bitDecode_bitEncode]

/-- One arc `0 → 1` of cost `2` between two vertices of weight `1`; bounds `B` and `K`. -/
private abbrev arc (B K : ℕ) : AcyclicPartitionInstance := (2, [1, 1], [(0, 1, 2)], B, K)

/-- With one block, no arc of the quotient digraph exists, so it has no cycle. -/
private theorem const_acyclic (i : AcyclicPartitionInstance) (b : ℕ) :
    ¬ Relation.TransGen (AcyclicPartition.quotientArc i fun _ => 0) b b := by
  intro h
  obtain ⟨c, ⟨hne, a, -, h1, h2⟩, -⟩ := Relation.TransGen.head'_iff.mp h
  exact hne (h1.symm.trans h2)

/-- Both vertices in one block of weight `2`, cutting no arc. -/
private theorem arc_two_one_feasible : AcyclicPartitionFeasible (arc 2 1) := by
  refine ⟨fun _ => 0, const_acyclic _, fun b => ?_, by decide⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · decide
  · rw [Finset.filter_false_of_mem fun v _ => by dsimp only; omega]
    simp

/-- Blocks of weight at most `1` separate the two vertices, and then the arc is cut at cost
`2 > 1`. -/
private theorem arc_one_one_infeasible : ¬ AcyclicPartitionFeasible (arc 1 1) := by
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

/-- The decision problem accepts the encoding of `arc 2 1`. -/
example : acyclicPartitionDec (bitEncode (arc 2 1)) = true := by
  have hw : WellFormed (arc 2 1) := by unfold WellFormed; decide
  simp [acyclicPartitionDec, bitDecode_bitEncode, hw, arc_two_one_feasible]

/-- It rejects the encoding of the well-formed instance `arc 1 1`. -/
example : WellFormed (arc 1 1) ∧ acyclicPartitionDec (bitEncode (arc 1 1)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [acyclicPartitionDec, bitDecode_bitEncode, arc_one_one_infeasible]⟩

/-- Two blocks `{0}` and `{1}` cut the arc at its cost: the cut cost counts each arc between
different blocks once. -/
example : (([(0, 1, 1)] : List (ℕ × ℕ × ℕ)).filter fun a =>
    decide ((fun v => v) a.1 ≠ (fun v => v) a.2.1)).map (fun a => a.2.2) = [1] := by
  decide

/-- The arcs `0 → 1` and `1 → 0` between different blocks form a cycle of the quotient
digraph, which feasibility forbids. -/
example : Relation.TransGen
    (quotientArc ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], 2, 2) : AcyclicPartitionInstance)
      fun v => v) 0 0 :=
  Relation.TransGen.tail (Relation.TransGen.single ⟨by decide, (0, 1, 1), by simp, rfl, rfl⟩)
    ⟨by decide, (1, 0, 1), by simp, rfl, rfl⟩

/-- Malformed: a vertex of weight `0`. One block fits the bound, so the feasibility predicate
alone accepts the instance; `WellFormed` is what rejects it. -/
example : AcyclicPartitionFeasible ((2, [0, 1], [(0, 1, 1)], 1, 1) : AcyclicPartitionInstance) ∧
    acyclicPartitionDec
      (bitEncode ((2, [0, 1], [(0, 1, 1)], 1, 1) : AcyclicPartitionInstance)) = false := by
  have hw : ¬ WellFormed ((2, [0, 1], [(0, 1, 1)], 1, 1) : AcyclicPartitionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, const_acyclic _, fun b => ?_, by decide⟩, by
    simp [acyclicPartitionDec, bitDecode_bitEncode, hw]⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · decide
  · rw [Finset.filter_false_of_mem fun v _ => by dsimp only; omega]
    simp

/-- Malformed: one weight for two vertices, a self-loop, an arc of cost `0`, and `B = 0`. -/
example : ¬ WellFormed ((2, [1], [], 1, 1) : AcyclicPartitionInstance) ∧
    ¬ WellFormed ((2, [1, 1], [(1, 1, 1)], 1, 1) : AcyclicPartitionInstance) ∧
    ¬ WellFormed ((2, [1, 1], [(0, 1, 0)], 1, 1) : AcyclicPartitionInstance) ∧
    ¬ WellFormed ((2, [1, 1], [], 0, 1) : AcyclicPartitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : acyclicPartitionDec [true] = false := by
  have h : bitDecode (α := AcyclicPartitionInstance) [true] = none := rfl
  simp [acyclicPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.AcyclicPartition
