/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphColoringBoxicityTwoDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringBoxicityTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    graphColoringBoxicityTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  simp [graphColoringBoxicityTwoDec, bitDecode_bitEncode]

/-- The edge on two vertices is the intersection graph of the unit squares `[0, 1]²` and
`[1, 2] × [0, 1]`, which touch along `x = 1`. -/
private theorem edge_boxes :
    BoxicityTwo.BoxicityTwoFeasible ((2, [(0, 1)]) : BoxicityTwo.BoxicityTwoInstance) := by
  refine ⟨fun v => if (v : ℕ) = 0 then (0, 0) else (1, 0),
    fun v => if (v : ℕ) = 0 then (1, 1) else (2, 1), fun v => ?_, fun u v huv => ?_⟩
  · fin_cases v <;> simp [Prod.mk_le_mk]
  · have hadj : (BoxicityTwo.Graph ((2, [(0, 1)]) : BoxicityTwo.BoxicityTwoInstance)).Adj u v := by
      simp only [BoxicityTwo.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      revert u v
      decide
    refine iff_of_true hadj ⟨(1, 0), ?_, ?_⟩ <;>
      (fin_cases u <;> fin_cases v <;> simp_all [Set.mem_Icc, Prod.mk_le_mk])

/-- Two isolated vertices are the intersection graph of the disjoint points `(0, 0)` and
`(1, 1)`. -/
private theorem pair_boxes :
    BoxicityTwo.BoxicityTwoFeasible ((2, []) : BoxicityTwo.BoxicityTwoInstance) := by
  refine ⟨fun v => if (v : ℕ) = 0 then (0, 0) else (1, 1),
    fun v => if (v : ℕ) = 0 then (0, 0) else (1, 1), fun v => le_rfl, fun u v huv => ?_⟩
  refine iff_of_false (by simp [BoxicityTwo.Graph, Cslib.Complexity.Karp.edgeGraph]) ?_
  rintro ⟨p, hu, hv⟩
  simp only [Set.mem_Icc, Prod.le_def] at hu hv
  fin_cases u <;> fin_cases v <;> simp_all <;> linarith

/-- The edge with `K` colours. -/
private abbrev edge (K : ℕ) : GraphColoringInstance := (2, [(0, 1)], K)

/-- The edge is a well-formed boxicity-two instance with two colours, and is accepted. -/
example : graphColoringBoxicityTwoDec (bitEncode (edge 2)) = true := by
  have hw : WellFormed (edge 2) :=
    ⟨by unfold GraphColoring.WellFormed; decide, by decide, edge_boxes⟩
  have hf : GraphColoring.GraphColoringFeasible (edge 2) :=
    (Graph (edge 2)).colorable_of_fintype.mono (by simp)
  simp [graphColoringBoxicityTwoDec, bitDecode_bitEncode, hw, hf]

/-- One colour cannot colour an edge, so the well-formed edge with one colour is rejected. -/
example : WellFormed (edge 1) ∧ graphColoringBoxicityTwoDec (bitEncode (edge 1)) = false := by
  have hf : ¬ GraphColoring.GraphColoringFeasible (edge 1) := by
    rintro ⟨c⟩
    exact c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph] : (Graph (edge 1)).Adj 0 1)
      (Subsingleton.elim _ _)
  exact ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide, edge_boxes⟩,
    by simp [graphColoringBoxicityTwoDec, bitDecode_bitEncode, hf]⟩

/-- More colours than vertices are feasible but violate `K ≤ n`. -/
example : GraphColoring.GraphColoringFeasible (edge 3) ∧ ¬ WellFormed (edge 3) :=
  ⟨(Graph (edge 3)).colorable_of_fintype.mono (by simp), fun h => absurd h.2.1.2 (by decide)⟩

/-- Malformed: zero colours, and an edge listed in both directions. -/
example : ¬ WellFormed (edge 0) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : GraphColoringInstance) :=
  ⟨fun h => absurd h.2.1.1 (by decide),
    fun h => absurd h.1 (by unfold GraphColoring.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphColoringBoxicityTwoDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [graphColoringBoxicityTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringBoxicityTwo
