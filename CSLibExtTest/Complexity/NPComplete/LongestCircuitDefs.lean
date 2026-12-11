/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LongestCircuitDefs

namespace MetaMathlibExt.Complexity.NPComplete.LongestCircuit

open SimpleGraph
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The triangle on `0, 1, 2` with edge lengths `a, b, c` and bound `K`. -/
private abbrev triangle (a b c K : ℕ) : LongestCircuitInstance :=
  (3, [(0, 1, a), (1, 2, b), (2, 0, c)], K)

/-- The closed walk `0, 1, 2, 0` around the triangle. -/
private def triangleWalk (a b c K : ℕ) : (Graph (triangle a b c K)).Walk 0 0 :=
  have h01 : (Graph (triangle a b c K)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph (triangle a b c K)).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph (triangle a b c K)).Adj 2 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  .cons h01 (.cons h12 (.cons h20 .nil))

/-- The walk `0, 1, 2, 0` is a cycle. -/
private theorem triangleWalk_isCycle (a b c K : ℕ) : (triangleWalk a b c K).IsCycle := by
  simp [triangleWalk, Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : LongestCircuitInstance) :
    longestCircuitDec (bitEncode i) = true ↔ WellFormed i ∧ LongestCircuitFeasible i := by
  simp [longestCircuitDec, bitDecode_bitEncode]

/-- `edgeLength` finds an edge in either orientation and defaults to `0` off the edges. -/
example : edgeLength (triangle 1 2 3 1) s(1, 0) = 1 ∧ edgeLength (triangle 1 2 3 1) s(0, 2) = 3 ∧
    edgeLength ((3, [(0, 1, 5)], 1) : LongestCircuitInstance) s(1, 2) = 0 := by
  decide

/-- Going around the triangle collects the three edge lengths. -/
private theorem triangle_total (a b c K : ℕ) :
    ((triangleWalk a b c K).edges.map (edgeLength (triangle a b c K))).sum = a + b + c := by
  simp [triangleWalk, edgeLength]
  omega

/-- The unit triangle has a cycle of total length `3`. -/
private theorem unit3_feasible : LongestCircuitFeasible (triangle 1 1 1 3) :=
  ⟨0, triangleWalk 1 1 1 3, triangleWalk_isCycle .., by rw [triangle_total]⟩

/-- The decision problem accepts the unit triangle with bound `3`. -/
example : longestCircuitDec (bitEncode (triangle 1 1 1 3)) = true := by
  have hw : WellFormed (triangle 1 1 1 3) := by unfold WellFormed; decide
  simp [longestCircuitDec, bitDecode_bitEncode, hw, unit3_feasible]

/-- A sum of values at most `1` is at most the number of terms. -/
private theorem sum_le_length {α : Type} (f : α → ℕ) (hf : ∀ x, f x ≤ 1) (l : List α) :
    (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := hf x
    omega

/-- A cycle on three vertices has at most three edges, each of length at most `1` here. -/
private theorem unit4_infeasible : ¬ LongestCircuitFeasible (triangle 1 1 1 4) := by
  rintro ⟨v, c, hc, hK⟩
  have hlen : c.length ≤ 3 := by
    have := hc.support_nodup.length_le_card
    simpa [Walk.length_support] using this
  have hedge : ∀ s : Sym2 (Fin 3), edgeLength (triangle 1 1 1 4) s ≤ 1 := by decide
  have hsum := sum_le_length _ hedge c.edges
  rw [Walk.length_edges] at hsum
  change 4 ≤ _ at hK
  omega

/-- The decision problem rejects the well-formed unit triangle with bound `4`. -/
example : WellFormed (triangle 1 1 1 4) ∧
    longestCircuitDec (bitEncode (triangle 1 1 1 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [longestCircuitDec, bitDecode_bitEncode, unit4_infeasible]

/-- An edge of length `0` still lets the triangle reach bound `2`, so feasibility alone holds. -/
private theorem zero_feasible : LongestCircuitFeasible (triangle 0 1 1 2) :=
  ⟨0, triangleWalk 0 1 1 2, triangleWalk_isCycle .., by rw [triangle_total]⟩

/-- Well-formedness requires positive edge lengths, so the decision problem rejects it. -/
example : ¬ WellFormed (triangle 0 1 1 2) ∧
    longestCircuitDec (bitEncode (triangle 0 1 1 2)) = false := by
  have hw : ¬ WellFormed (triangle 0 1 1 2) := by unfold WellFormed; decide
  exact ⟨hw, by simp [longestCircuitDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: bound `0`, and an edge listed in both directions. -/
example : ¬ WellFormed (triangle 1 1 1 0) ∧
    ¬ WellFormed ((3, [(0, 1, 1), (1, 0, 1)], 1) : LongestCircuitInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : longestCircuitDec [true] = false := by
  have h : bitDecode (α := LongestCircuitInstance) [true] = none := rfl
  simp [longestCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.LongestCircuit
