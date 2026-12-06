/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortestPathNegativeLengthsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShortestPathNegativeLengths

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ShortestPathNegativeLengthsInstance) :
    shortestPathNegativeLengthsDec (bitEncode i) = true ↔ WellFormed i ∧ ShortestPathNegativeLengthsFeasible i := by
  simp [shortestPathNegativeLengthsDec, bitDecode_bitEncode]

/-- `edgeLength` reads `l⁺ - l⁻` for the listed edge in either orientation, and `0` for a pair
that is not listed. -/
example :
    edgeLength ((3, [(0, 1, (2, 5))], (0, 0), 0, 1) : ShortestPathNegativeLengthsInstance)
        s(1, 0) = -3 ∧
      edgeLength ((3, [(0, 1, (2, 5))], (0, 0), 0, 1) : ShortestPathNegativeLengthsInstance)
        s(1, 2) = 0 := by
  decide

/-- The edge `0 - 1` of length `-5` is a path meeting the bound `-5`. -/
example :
    shortestPathNegativeLengthsDec (bitEncode
      ((2, [(0, 1, (0, 5))], (0, 5), 0, 1) : ShortestPathNegativeLengthsInstance)) = true := by
  have h01 : (Graph ((2, [(0, 1, (0, 5))], (0, 5), 0, 1) :
      ShortestPathNegativeLengthsInstance)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 0, 1, rfl, rfl, .cons h01 .nil,
    SimpleGraph.Walk.IsPath.cons .nil (by simp), by
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
      decide⟩

/-- Without edges no path leads from `0` to `1`. -/
example :
    WellFormed ((2, [], (5, 0), 0, 1) : ShortestPathNegativeLengthsInstance) ∧
      shortestPathNegativeLengthsDec
        (bitEncode ((2, [], (5, 0), 0, 1) : ShortestPathNegativeLengthsInstance)) = false := by
  have hf : ¬ ShortestPathNegativeLengthsFeasible
      ((2, [], (5, 0), 0, 1) : ShortestPathNegativeLengthsInstance) := by
    rintro ⟨s, t, hs, ht, p, -⟩
    have hbot : Graph ((2, [], (5, 0), 0, 1) : ShortestPathNegativeLengthsInstance) = ⊥ := by
      ext u v
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    have := p.reachable
    rw [hbot, SimpleGraph.reachable_bot] at this
    subst this
    simp_all
  exact ⟨by unfold WellFormed; decide,
    by simp [shortestPathNegativeLengthsDec, bitDecode_bitEncode, hf]⟩

/-- An endpoint outside the vertex set is malformed. -/
example : ¬ WellFormed ((2, [], (0, 0), 0, 2) : ShortestPathNegativeLengthsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : shortestPathNegativeLengthsDec [true] = false := by
  have h : bitDecode (α := ShortestPathNegativeLengthsInstance) [true] = none := rfl
  simp [shortestPathNegativeLengthsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortestPathNegativeLengths
