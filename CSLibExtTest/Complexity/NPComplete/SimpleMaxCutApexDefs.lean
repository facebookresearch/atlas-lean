/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutApexDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutApex

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutApexDec (bitEncode i) = true ↔ WellFormed i ∧ SimpleMaxCutApexFeasible i := by
  simp [simpleMaxCutApexDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A cut is a sublist of the edges that cross `S`, so if no `S` below `n` crosses more than `b`
edges, no bound above `b` is met. -/
private theorem not_maxCut_of_le (i : MaxCutInstance) (b : ℕ)
    (h : ∀ S ∈ (Finset.range i.1).powerset, (i.2.1.filter fun e =>
      decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).length ≤ b)
    (hb : b < i.2.2) : ¬ MaxCutFeasible i := by
  rintro ⟨S, hS, cut, hsub, hK, hcross⟩
  have hf := hsub.filter (fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)))
  rw [List.filter_eq_self.mpr fun e he => by simpa using hcross e he] at hf
  have := h S (Finset.mem_powerset.mpr fun v hv => Finset.mem_range.mpr (hS v hv))
  have := hf.length_le
  omega

/-- The empty cut meets the bound `0`. -/
private theorem maxCut_zero (n : ℕ) (es : List (ℕ × ℕ)) : MaxCutFeasible ((n, es,
    0) : MaxCutInstance) :=
  ⟨∅, by simp, [], List.nil_sublist _, le_rfl, by simp⟩

/-- Deleting `0` from the edge leaves one vertex, which is drawn at the origin: the edge is an apex
graph. -/
private theorem edge_isApex : IsApex (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]) := by
  have hsub : ∀ a b : {w : Fin 2 // w ≠ 0}, a = b := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
    Subtype.ext (by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd rfl ha | exact absurd rfl hb)
  refine ⟨0, Or.inr ⟨fun _ => (0, 0), fun a b _ => hsub a b, fun v w h => ?_, fun v w _ _ h => ?_⟩⟩
  · exact absurd (hsub v w) h.ne
  · exact absurd (hsub v w) h.ne

/-- The edge is apex and cut by `{0}`: the decision problem accepts the bound `1`. -/
example : simpleMaxCutApexDec (bitEncode ((2, [(0, 1)], 1) : MaxCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MaxCutInstance) :=
      ⟨by unfold MaxCut.WellFormed; decide, edge_isApex, by decide⟩
  have hf : SimpleMaxCutApexFeasible ((2, [(0, 1)], 1) : MaxCutInstance) :=
    ⟨{0}, by decide, [(0, 1)], by decide, by decide, by decide⟩
  simp [simpleMaxCutApexDec, bitDecode_bitEncode, hw, hf]

/-- The edge has one edge to cut: the decision problem rejects the bound `2`. -/
example : WellFormed ((2, [(0, 1)], 2) : MaxCutInstance) ∧ simpleMaxCutApexDec (bitEncode ((2,
    [(0, 1)], 2) : MaxCutInstance)) = false := by
  have hf : ¬ SimpleMaxCutApexFeasible ((2, [(0, 1)], 2) : MaxCutInstance) :=
    not_maxCut_of_le _ 1 (by decide) (by decide)
  exact ⟨⟨by unfold MaxCut.WellFormed; decide, edge_isApex, by decide⟩,
      by simp [simpleMaxCutApexDec, bitDecode_bitEncode, hf]⟩

/-- The empty cut meets `K = 0`, but `K` must be positive. -/
example : SimpleMaxCutApexFeasible ((2, [(0, 1)], 0) : MaxCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : MaxCutInstance) :=
  ⟨maxCut_zero _ _, fun h => absurd h.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutApexDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutApexDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutApex
