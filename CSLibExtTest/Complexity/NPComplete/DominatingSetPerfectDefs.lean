/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetPerfectDefs

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPerfect

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingSetPerfectDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetPerfectDec, bitDecode_bitEncode]

/-- A single vertex induces only graphs without edges, each colored with as many colors as its
largest clique has vertices: `0` for the empty set and `1` for the vertex. -/
private theorem isPerfect_one : IsPerfect (Graph ((1, [], 1) : DominatingSetInstance)) := by
  intro s
  have hbot : (Graph ((1, [], 1) : DominatingSetInstance)).induce s = ⊥ := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [hbot]
  rcases isEmpty_or_nonempty s with hs | hs
  · simp [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty, SimpleGraph.cliqueNum_of_isEmpty]
  · simp [SimpleGraph.chromaticNumber_bot, SimpleGraph.cliqueNum_bot]

/-- A single vertex is a perfect graph that dominates itself. -/
example :
    dominatingSetPerfectDec (bitEncode ((1, [], 1) : DominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, isPerfect_one, by decide,
    by decide⟩, ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetPerfectDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetPerfectDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPerfect
