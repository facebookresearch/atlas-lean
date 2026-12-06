/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphMotifDefs

namespace MetaMathlibExt.Complexity.NPComplete.GraphMotif

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : GraphMotifInstance) :
    graphMotifDec (bitEncode i) = true ↔ WellFormed i ∧ GraphMotifFeasible i := by
  simp [graphMotifDec, bitDecode_bitEncode]

/-- Two vertices joined by an edge, colored `0` and `1`, with motif `{0, 1}`. -/
private abbrev yes : GraphMotifInstance := (2, [(0, 1)], [0, 1], [0, 1])

/-- Two vertices with no edge, colored `0` and `1`, with motif `{0, 1}`. -/
private abbrev no : GraphMotifInstance := (2, [], [0, 1], [0, 1])

/-- The instance `yes` is well formed. -/
example : WellFormed yes := by unfold WellFormed; decide

/-- The instance `no` is well formed. -/
example : WellFormed no := by unfold WellFormed; decide

/-- `color` reads a missing color as `0`. -/
example : color ((1, [], [], []) : GraphMotifInstance) 0 = 0 := rfl

/-- Both vertices of `yes` form a connected set with color multiset `{0, 1}`. -/
private theorem yes_feasible : GraphMotifFeasible yes := by
  refine ⟨Finset.univ, ?_, by decide⟩
  have h01 : ((Graph yes).induce (Finset.univ : Finset (Fin 2))).Adj ⟨0, by simp⟩ ⟨1, by simp⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have : Nonempty ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := ⟨⟨0, by simp⟩⟩
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  fin_cases u <;> fin_cases v
  · rfl
  · exact h01.reachable
  · exact h01.symm.reachable
  · rfl

/-- In a graph with no edge, the induced subgraph on any set has no edge, so only equal vertices
are reachable. -/
private theorem reachable_of_no_edges {n : ℕ} {C : List ℕ} {M : List ℕ} {S : Set (Fin n)}
    {u v : S} (h : ((Graph (n, [], C, M)).induce S).Reachable u v) : u = v := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The instance `no` is infeasible: only the set of both vertices has color multiset `{0, 1}`,
and with no edge it is not connected. -/
private theorem no_not_feasible : ¬ GraphMotifFeasible no := by
  rintro ⟨S, hconn, hS⟩
  have hmem : ∀ c ∈ ([0, 1] : List ℕ), ∃ v ∈ S, color no v = c := by
    intro c hc
    have : c ∈ S.val.map (color no) := by rw [hS]; simpa using hc
    simpa using this
  obtain ⟨a, ha, hca⟩ := hmem 0 (by simp)
  obtain ⟨b, hb, hcb⟩ := hmem 1 (by simp)
  have hab := reachable_of_no_edges (hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
  have : a = b := congrArg Subtype.val hab
  subst this
  omega

/-- The empty motif is rejected: only the empty set has the empty color multiset, and Mathlib's
`Connected` asks for a vertex. -/
example : WellFormed ((1, [], [0], []) : GraphMotifInstance) ∧
    ¬ GraphMotifFeasible ((1, [], [0], []) : GraphMotifInstance) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨S, hconn, hS⟩
  have hS0 : S = ∅ := by
    have : S.val.map (color ((1, [], [0], []) : GraphMotifInstance)) = 0 := hS
    simpa [Multiset.map_eq_zero] using this
  subst hS0
  obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
  simp at hv

/-- The decision problem accepts the encoding of `yes`. -/
example : graphMotifDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  simp [graphMotifDec, bitDecode_bitEncode, hw, yes_feasible]

/-- It rejects the encoding of `no`, a well-formed instance whose motif set is disconnected. -/
example : graphMotifDec (bitEncode no) = false := by
  simp [graphMotifDec, bitDecode_bitEncode, no_not_feasible]

/-- It rejects a malformed feasible instance: with two colors for one vertex, `color` still reads
the first, so the single vertex matches the motif `{5}`, and only well formedness rejects it. -/
example : GraphMotifFeasible ((1, [], [5, 6], [5]) : GraphMotifInstance) ∧
    graphMotifDec (bitEncode ((1, [], [5, 6], [5]) : GraphMotifInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [5, 6], [5]) : GraphMotifInstance) := by
    unfold WellFormed; decide
  have : Nonempty ((Finset.univ : Finset (Fin 1)) : Set (Fin 1)) := ⟨⟨0, by simp⟩⟩
  refine ⟨⟨Finset.univ, SimpleGraph.Connected.mk (fun u v => ?_), by decide⟩, ?_⟩
  · rw [Subsingleton.elim u v]
  · simp [graphMotifDec, bitDecode_bitEncode, hw]

/-- Malformed: a loop. -/
example : ¬ WellFormed ((2, [(1, 1)], [0, 1], [0]) : GraphMotifInstance) := by
  unfold WellFormed; decide

/-- Malformed: too few colors. -/
example : ¬ WellFormed ((2, [], [0], [0]) : GraphMotifInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : graphMotifDec [true] = false := by
  have h : bitDecode (α := GraphMotifInstance) [true] = none := rfl
  simp [graphMotifDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphMotif
