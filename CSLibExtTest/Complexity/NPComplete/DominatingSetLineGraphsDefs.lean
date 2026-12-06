/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetLineGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetLineGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
  (DominatingSetInstance Graph DominatingSetFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingSetLineGraphsDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetLineGraphsDec, bitDecode_bitEncode]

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
example : dominatingSetLineGraphsDec (bitEncode ((1, [], 2) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.2.1 (by decide)
  simp [dominatingSetLineGraphsDec, bitDecode_bitEncode, hw]

/-- The bound `0` is malformed. -/
example : dominatingSetLineGraphsDec (bitEncode ((1, [], 0) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.1 (by decide)
  simp [dominatingSetLineGraphsDec, bitDecode_bitEncode, hw]

/-- The single edge on `Fin 2`. -/
private abbrev edge : SimpleGraph (Fin 2) := ⊤

/-- The single edge is the only edge of `edge`. -/
private theorem edge_edgeSet (e : edge.edgeSet) : e = ⟨s(0, 1), by simp⟩ := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using he
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- The isomorphism between the graph on one vertex and the line graph of a single edge. -/
private def isoOne : Graph ((1, [], 1) : DominatingSetInstance) ≃g edge.lineGraph where
  toFun _ := ⟨s(0, 1), by simp⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv e := (edge_edgeSet e).symm
  map_rel_iff' {a b} := by
    rw [Subsingleton.elim a b]
    simp

/-- A single vertex is the line graph of a single edge. -/
private theorem isLineGraph_one :
    MetaMathlibExt.SimpleGraph.IsLineGraph (Graph ((1, [], 1) : DominatingSetInstance)) :=
  ⟨2, edge, ⟨isoOne⟩⟩

/-- A single vertex is a line graph that dominates itself. -/
example :
    dominatingSetLineGraphsDec (bitEncode ((1, [], 1) : DominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide,
    isLineGraph_one⟩, ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetLineGraphsDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetLineGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetLineGraphs
