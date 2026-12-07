/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCircleGraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCircleGraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesCircleGraphInstance) :
    partitionIntoCliquesCircleGraphDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesCircleGraphFeasible i := by
  simp [partitionIntoCliquesCircleGraphDec, bitDecode_bitEncode]

/-- Two chords whose endpoints interleave cross, so their vertices are adjacent. -/
example : (circleGraph [(0, 2), (1, 3)]).Adj 0 1 := by simp [circleGraph]

/-- Nested chords do not cross, so their vertices are not adjacent. -/
example : ¬ (circleGraph [(0, 3), (1, 2)]).Adj 0 1 := by simp [circleGraph]

/-- Two crossing chords form one clique: the decision problem accepts the bound `1`. -/
example :
    partitionIntoCliquesCircleGraphDec (bitEncode (([(0, 2), (1, 3)],
        1) : PartitionIntoCliquesCircleGraphInstance)) = true := by
  have hw : WellFormed (([(0, 2), (1, 3)],
      1) : PartitionIntoCliquesCircleGraphInstance) := by unfold WellFormed; decide
  have hf : PartitionIntoCliquesCircleGraphFeasible (([(0, 2), (1, 3)],
      1) : PartitionIntoCliquesCircleGraphInstance) := by
    refine ⟨1, le_rfl, fun _ => 0, fun _ x _ y _ hxy => ?_⟩
    simp only [circleGraph, SimpleGraph.fromRel_adj]
    fin_cases x <;> fin_cases y <;> simp_all
  simp [partitionIntoCliquesCircleGraphDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint chords are not adjacent, so one clique cannot cover them: the well-formed bound
`1` is rejected. -/
example : WellFormed (([(0, 1), (2, 3)], 1) : PartitionIntoCliquesCircleGraphInstance) ∧
    partitionIntoCliquesCircleGraphDec (bitEncode (([(0, 1), (2, 3)],
        1) : PartitionIntoCliquesCircleGraphInstance)) = false := by
  have h : ¬ PartitionIntoCliquesCircleGraphFeasible (([(0, 1), (2, 3)],
      1) : PartitionIntoCliquesCircleGraphInstance) := by
    rintro ⟨k, hk, c, hc⟩
    have e : c 1 = c 0 := Fin.ext (by have := (c 0).isLt; have := (c 1).isLt; omega)
    have := hc (c 0) (show c 0 = c 0 from rfl) (show c 1 = c 0 from e) (by decide)
    simp [circleGraph] at this
  exact ⟨by unfold WellFormed; decide, by simp [partitionIntoCliquesCircleGraphDec,
      bitDecode_bitEncode, h]⟩

/-- Chords sharing the endpoint `2` are malformed, although two cliques cover them. -/
example :
    PartitionIntoCliquesCircleGraphFeasible (([(0, 2), (2, 3)],
        2) : PartitionIntoCliquesCircleGraphInstance) ∧
    partitionIntoCliquesCircleGraphDec (bitEncode (([(0, 2), (2, 3)],
        2) : PartitionIntoCliquesCircleGraphInstance)) = false := by
  have h : ¬ WellFormed (([(0, 2), (2, 3)],
      2) : PartitionIntoCliquesCircleGraphInstance) := by unfold WellFormed; decide
  refine ⟨⟨2, le_rfl, id, fun j x hx y hy hxy => ?_⟩, by simp [partitionIntoCliquesCircleGraphDec,
      bitDecode_bitEncode, h]⟩
  simp only [Set.mem_ofPred_eq, id] at hx hy
  exact absurd (hx.trans hy.symm) hxy

/-- A chord must be listed with its smaller endpoint first. -/
example :
    ¬ WellFormed (([(2, 0)],
        1) : PartitionIntoCliquesCircleGraphInstance) := by unfold WellFormed; decide

/-- The bound may not exceed the number of chords, although the instance is feasible. -/
example :
    ¬ WellFormed (([(0, 2), (1, 3)],
        3) : PartitionIntoCliquesCircleGraphInstance) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesCircleGraphDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesCircleGraphInstance) [true] = none := rfl
  simp [partitionIntoCliquesCircleGraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCircleGraph
