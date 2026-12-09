/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphInferenceInstance) :
    graphInferenceDegreeThreeTreesDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphInferenceFeasible i := by
  simp [graphInferenceDegreeThreeTreesDec, bitDecode_bitEncode]

/-- Every edge of the path graph on two vertices is the edge `0 - 1`. -/
private theorem path2_edge (e : Sym2 (Fin 2)) (he : e ∈ (SimpleGraph.pathGraph 2).edgeSet) :
    e = s(0, 1) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- The edge `0 - 1` of the path graph on two vertices. -/
private theorem path2_adj : (SimpleGraph.pathGraph 2).Adj 0 1 :=
  SimpleGraph.pathGraph_adj.2 (by decide)

/-- One edge labelled `5`, walked once: the label sequence `[5]` comes from a tree with one
edge. Accepted with `k = 1`. -/
example :
    graphInferenceDegreeThreeTreesDec (bitEncode (([5], 1) : GraphInferenceInstance)) = true := by
  have hw : WellFormed (([5], 1) : GraphInferenceInstance) := by unfold WellFormed; decide
  have hf : GraphInferenceFeasible (([5], 1) : GraphInferenceInstance) := by
    classical
    refine ⟨2, SimpleGraph.pathGraph 2, fun _ => 5, SimpleGraph.isTree_pathGraph_add_one 1,
      fun v => ?_, ?_, 0, 1, .cons path2_adj .nil, fun e he => ?_, by simp⟩
    · have h := (SimpleGraph.pathGraph 2).degree_lt_card_verts v
      have h' : (SimpleGraph.pathGraph 2).degree v ≤ 3 := by rw [Fintype.card_fin] at h; omega
      convert h'
    · calc (SimpleGraph.pathGraph 2).edgeSet.ncard ≤ ({s(0, 1)} : Set (Sym2 (Fin 2))).ncard :=
            Set.ncard_le_ncard (fun e he => path2_edge e he) (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    · simp [path2_edge e he]
  simp [graphInferenceDegreeThreeTreesDec, bitDecode_bitEncode, hw, hf]

/-- A walk with labels `5, 6` uses two edges with different labels, but a tree with at most one
edge has at most one label: the well-formed instance is rejected. -/
example : WellFormed (([5, 6], 1) : GraphInferenceInstance) ∧
    graphInferenceDegreeThreeTreesDec (bitEncode (([5, 6],
        1) : GraphInferenceInstance)) = false := by
  have h : ¬ GraphInferenceFeasible (([5, 6], 1) : GraphInferenceInstance) := by
    rintro ⟨m, G, c, -, -, hcard, u, v, w, -, hlab⟩
    have hsub := w.edges_subset_edgeSet
    obtain ⟨e₁, e₂, he⟩ : ∃ e₁ e₂, w.edges = [e₁, e₂] := by
      have hlen := congrArg List.length hlab
      simp only [List.length_map] at hlen
      rcases hw : w.edges with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> simp_all
    rw [he] at hlab hsub
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlab
    have h12 := (Set.ncard_le_one (Set.toFinite _)).mp hcard e₁ (hsub (by simp)) e₂ (hsub (by simp))
    rw [h12] at hlab
    omega
  exact ⟨by unfold WellFormed; decide,
    by simp [graphInferenceDegreeThreeTreesDec, bitDecode_bitEncode, h]⟩

/-- The bound must be positive: the empty sequence comes from the one-vertex tree with no edge,
but `k = 0` is malformed. -/
example : GraphInferenceFeasible (([], 0) : GraphInferenceInstance) ∧
    ¬ WellFormed (([], 0) : GraphInferenceInstance) := by
  refine ⟨?_, by unfold WellFormed; decide⟩
  classical
  refine ⟨1, SimpleGraph.pathGraph 1, fun _ => 0, SimpleGraph.isTree_pathGraph_add_one 0,
    fun v => ?_, ?_, 0, 0, .nil, fun e he => ?_, rfl⟩
  · have h := (SimpleGraph.pathGraph 1).degree_lt_card_verts v
    have h' : (SimpleGraph.pathGraph 1).degree v ≤ 3 := by rw [Fintype.card_fin] at h; omega
    convert h'
  · rw [Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact he.ne (Subsingleton.elim a b)
  · induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact absurd (Subsingleton.elim a b) he.ne

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphInferenceDegreeThreeTreesDec [true] = false := by
  have h : bitDecode (α := GraphInferenceInstance) [true] = none := rfl
  simp [graphInferenceDegreeThreeTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees
