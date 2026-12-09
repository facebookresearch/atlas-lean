/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedKDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedK

open DegreeConstrainedSpanningTree (DegreeConstrainedSpanningTreeFeasible)
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (K : ℕ) (i : DegreeConstrainedSpanningTreeFixedKInstance) :
    degreeConstrainedSpanningTreeFixedKDec K (bitEncode i) = true ↔
      WellFormed K i ∧ DegreeConstrainedSpanningTreeFeasible (withBound K i) := by
  simp [degreeConstrainedSpanningTreeFixedKDec, bitDecode_bitEncode]

/-- The path `0 — 1 — 2`. -/
private abbrev path : DegreeConstrainedSpanningTreeFixedKInstance := (3, [(0, 1), (1, 2)])

/-- `withBound` attaches the fixed bound as the instance's `K`. -/
example : withBound 2 path = (3, [(0, 1), (1, 2)], 2) := rfl

/-- The path is connected. -/
private theorem path_connected : (edgeGraph 3 [(0, 1), (1, 2)]).Connected := by
  have h01 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj 0 1 := by simp [edgeGraph]
  have h12 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj 1 2 := by simp [edgeGraph]
  have r : ∀ v, (edgeGraph 3 [(0, 1), (1, 2)]).Reachable 0 v := by
    intro v
    fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

/-- For `K = 2` the decision problem accepts the path: it is its own spanning tree. -/
example : degreeConstrainedSpanningTreeFixedKDec 2 (bitEncode path) = true := by
  have hw : WellFormed 2 path :=
    ⟨by unfold DegreeConstrainedSpanningTree.WellFormed withBound; decide, by decide⟩
  have hf : DegreeConstrainedSpanningTreeFeasible (withBound 2 path) :=
    ⟨[(0, 1), (1, 2)], List.Sublist.refl _, by decide, rfl, path_connected,
      fun v _ ⟨D, hD, hlen, _⟩ => by
        have := hD.length_le; simp [withBound] at this hlen; omega⟩
  simp [degreeConstrainedSpanningTreeFixedKDec, bitDecode_bitEncode, hw, hf]

/-- For `K = 1` it rejects the path: both edges are needed and both meet vertex `1`. -/
example : WellFormed 1 path ∧
    degreeConstrainedSpanningTreeFixedKDec 1 (bitEncode path) = false := by
  have hf : ¬ DegreeConstrainedSpanningTreeFeasible (withBound 1 path) := by
    rintro ⟨T, hsub, -, hlen, -, hdeg⟩
    have : T = [(0, 1), (1, 2)] := hsub.eq_of_length (by rw [hlen]; rfl)
    subst this
    exact hdeg 1 (by decide) ⟨[(0, 1), (1, 2)], List.Sublist.refl _, rfl, by decide⟩
  exact ⟨⟨by unfold DegreeConstrainedSpanningTree.WellFormed withBound; decide, by decide⟩,
    by simp [degreeConstrainedSpanningTreeFixedKDec, bitDecode_bitEncode, hf]⟩

/-- Malformed but feasible: the fixed bound `3` exceeds the two vertices of the single edge,
whose one-edge spanning tree meets it; the parent instance is well formed, and the decision
problem rejects the instance only through `K ≤ n`. -/
example : DegreeConstrainedSpanningTree.WellFormed (withBound 3 (2, [(0, 1)])) ∧
    DegreeConstrainedSpanningTreeFeasible (withBound 3 (2, [(0, 1)])) ∧
    degreeConstrainedSpanningTreeFixedKDec 3
      (bitEncode ((2, [(0, 1)]) : DegreeConstrainedSpanningTreeFixedKInstance)) = false := by
  have hw : ¬ WellFormed 3 (2, [(0, 1)]) := fun h => absurd h.2 (by decide)
  have hconn : (edgeGraph 2 [(0, 1)]).Connected := by
    have h : (edgeGraph 2 [(0, 1)]).Adj 0 1 := by simp [edgeGraph]
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact .refl _
    · exact h.reachable
    · exact h.symm.reachable
    · exact .refl _
  refine ⟨by unfold DegreeConstrainedSpanningTree.WellFormed withBound; decide,
    ⟨[(0, 1)], by simp [withBound], by decide, rfl, hconn, fun v _ ⟨D, hD, hlen, _⟩ => ?_⟩,
    by simp [degreeConstrainedSpanningTreeFixedKDec, bitDecode_bitEncode, hw]⟩
  have := hD.length_le
  simp [withBound] at this hlen
  omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (K : ℕ) : degreeConstrainedSpanningTreeFixedKDec K [true] = false := by
  have h : bitDecode (α := DegreeConstrainedSpanningTreeFixedKInstance) [true] = none := rfl
  simp [degreeConstrainedSpanningTreeFixedKDec, h]

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedK
