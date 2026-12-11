/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortestCircuitNegativeLengthsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCircuitNegativeLengths

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ShortestCircuitNegativeLengthsInstance) :
    shortestCircuitNegativeLengthsDec (bitEncode i) = true ↔ WellFormed i ∧ ShortestCircuitNegativeLengthsFeasible i := by
  simp [shortestCircuitNegativeLengthsDec, bitDecode_bitEncode]

/-- The triangle `0 - 1 - 2` with every edge of length `-1`, and the bound `K = 0 - k`. -/
private abbrev triangle (k : ℕ) : ShortestCircuitNegativeLengthsInstance :=
  (3, [(0, 1, (0, 1)), (1, 2, (0, 1)), (2, 0, (0, 1))], (0, k))

/-- `edgeLength` reads `l⁺ - l⁻` for the listed edge in either orientation, and `0` for a pair
that is not listed. -/
example :
    edgeLength ((3, [(0, 1, (2, 5))], (0, 0)) : ShortestCircuitNegativeLengthsInstance) s(1, 0) =
        -3 ∧
      edgeLength ((3, [(0, 1, (2, 5))], (0, 0)) : ShortestCircuitNegativeLengthsInstance)
        s(1, 2) = 0 := by
  decide

/-- The triangle is a circuit of length `-3`, meeting the bound `-3`. -/
example : shortestCircuitNegativeLengthsDec (bitEncode (triangle 3)) = true := by
  have h01 : (Graph (triangle 3)).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph (triangle 3)).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph (triangle 3)).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 0,
    .cons h01 (.cons h12 (.cons h20 .nil)), ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, by simp, ?_⟩ <;>
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      decide
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
    decide

/-- A graph on two vertices has no circuit, which needs three distinct vertices. -/
example :
    WellFormed ((2, [(0, 1, (0, 1))], (5, 0)) : ShortestCircuitNegativeLengthsInstance) ∧
      shortestCircuitNegativeLengthsDec
        (bitEncode ((2, [(0, 1, (0, 1))], (5, 0)) : ShortestCircuitNegativeLengthsInstance)) =
          false := by
  have hf : ¬ ShortestCircuitNegativeLengthsFeasible
      ((2, [(0, 1, (0, 1))], (5, 0)) : ShortestCircuitNegativeLengthsInstance) := by
    rintro ⟨v, c, hc, -⟩
    have h3 := hc.three_le_length
    have hn := hc.support_nodup.length_le_card
    rw [List.length_tail, SimpleGraph.Walk.length_support] at hn
    simp at hn
    omega
  exact ⟨by unfold WellFormed; decide,
    by simp [shortestCircuitNegativeLengthsDec, bitDecode_bitEncode, hf]⟩

/-- An edge listed in both orientations is malformed. -/
example :
    shortestCircuitNegativeLengthsDec (bitEncode
      ((2, [(0, 1, (0, 1)), (1, 0, (0, 1))], (0, 0)) : ShortestCircuitNegativeLengthsInstance)) =
        false := by
  have hw : ¬ WellFormed
      ((2, [(0, 1, (0, 1)), (1, 0, (0, 1))], (0, 0)) : ShortestCircuitNegativeLengthsInstance) := by
    unfold WellFormed; decide
  simp [shortestCircuitNegativeLengthsDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : shortestCircuitNegativeLengthsDec [true] = false := by
  have h : bitDecode (α := ShortestCircuitNegativeLengthsInstance) [true] = none := rfl
  simp [shortestCircuitNegativeLengthsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortestCircuitNegativeLengths
