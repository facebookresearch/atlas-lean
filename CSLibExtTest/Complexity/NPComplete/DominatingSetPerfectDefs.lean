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

/-- A single vertex dominates itself. -/
example : DominatingSet.DominatingSetFeasible ((1, [], 1) : DominatingSet.DominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
example : ¬ DominatingSet.DominatingSetFeasible ((2, [], 1) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨S, hS, hdom⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- A bound above the number of vertices is malformed. -/
example : dominatingSetPerfectDec (bitEncode ((1, [], 2) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.2.2 (by decide)
  simp [dominatingSetPerfectDec, bitDecode_bitEncode, hw]

/-- The bound `0` is malformed. -/
example : dominatingSetPerfectDec (bitEncode ((1, [], 0) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.2.1 (by decide)
  simp [dominatingSetPerfectDec, bitDecode_bitEncode, hw]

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
