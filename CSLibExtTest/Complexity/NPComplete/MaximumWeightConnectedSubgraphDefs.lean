/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumWeightConnectedSubgraphInstance) :
    maximumWeightConnectedSubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumWeightConnectedSubgraphFeasible i := by
  simp [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode]

/-- A weight is its positive part minus its negative part. -/
example : weight (1, [], [(0, 5)], (0, 0)) 0 = -5 := by decide

/-- A missing weight reads as `0`. -/
example : weight (1, [], [], (0, 0)) 0 = 0 := by decide

/-- The single vertex of a one-vertex instance induces a connected subgraph. -/
private theorem point_connected (i : MaximumWeightConnectedSubgraphInstance) (h : i.1 = 1) :
    ((Graph i).induce ((Finset.univ : Finset (Fin i.1)) : Set (Fin i.1))).Connected := by
  obtain ⟨n, E, w, B⟩ := i
  subst h
  have : Nonempty ((Finset.univ : Finset (Fin 1)) : Set (Fin 1)) := ⟨⟨0, by simp⟩⟩
  exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩

/-- One vertex of weight three and the bound two. -/
private abbrev yes : MaximumWeightConnectedSubgraphInstance := (1, [], [(3, 0)], (2, 0))

/-- The one-vertex instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The single vertex has weight three, meeting the bound two. -/
private theorem yes_feasible : MaximumWeightConnectedSubgraphFeasible yes :=
  ⟨Finset.univ, point_connected yes rfl, by decide⟩

/-- The one-vertex instance is accepted. -/
example : maximumWeightConnectedSubgraphDec (bitEncode yes) = true := by
  simp [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- Two vertices of weight one with no edge, and the bound two. -/
private abbrev no : MaximumWeightConnectedSubgraphInstance := (2, [], [(1, 0), (1, 0)], (2, 0))

/-- The edgeless two-vertex instance is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed; decide

/-- Reaching the bound two needs both vertices, which no edge joins. -/
private theorem no_not_feasible : ¬ MaximumWeightConnectedSubgraphFeasible no := by
  rintro ⟨S, hconn, hw⟩
  have hS : ∀ S : Finset (Fin 2), bound no ≤ ∑ v ∈ S, weight no v → S = Finset.univ := by
    decide
  obtain rfl := hS S hw
  obtain ⟨p⟩ := hconn.preconnected ⟨0, by simp⟩ ⟨1, by simp⟩
  cases p with
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The edgeless instance is rejected although it is well formed. -/
example : maximumWeightConnectedSubgraphDec (bitEncode no) = false := by
  simp [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, no_not_feasible]

/-- One vertex and no weight listed, with bound zero. -/
private abbrev missing : MaximumWeightConnectedSubgraphInstance := (1, [], [], (0, 0))

/-- With its weight read as `0`, the vertex meets the bound zero. -/
private theorem missing_feasible : MaximumWeightConnectedSubgraphFeasible missing :=
  ⟨Finset.univ, point_connected missing rfl, by decide⟩

/-- A missing weight makes the instance malformed. -/
private theorem missing_not_wellFormed : ¬ WellFormed missing := by unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance with a missing weight is rejected. -/
example : maximumWeightConnectedSubgraphDec (bitEncode missing) = false := by
  simp [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, missing_not_wellFormed]

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed (2, [(0, 1), (1, 0)], [(0, 0), (0, 0)], (0, 0)) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumWeightConnectedSubgraphDec [true] = false := by
  have h : bitDecode (α := MaximumWeightConnectedSubgraphInstance) [true] = none := rfl
  simp [maximumWeightConnectedSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
