/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeedbackVertexSetInstance) :
    feedbackVertexSetDec (bitEncode i) = true ↔ WellFormed i ∧ FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle (K : ℕ) : FeedbackVertexSetInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The path `0 - 1 - 2` is the path graph on three vertices. -/
private theorem path_graph :
    Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)] = SimpleGraph.pathGraph 3 := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem path_isAcyclic :
    (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).IsAcyclic := by
  rw [path_graph]; exact ((SimpleGraph.isTree_pathGraph (n := 3)).2 (by decide)).2

private theorem triangle_adj (K : ℕ) (u v : Fin 3) (h : u ≠ v) : (Graph (triangle K)).Adj u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- The direct path `0 - 2` of the triangle. -/
private def directWalk : (Graph (triangle 0)).Walk 0 2 :=
  .cons (triangle_adj 0 0 2 (by decide)) .nil

/-- The path `0 - 1 - 2` of the triangle. -/
private def aroundWalk : (Graph (triangle 0)).Walk 0 2 :=
  .cons (triangle_adj 0 0 1 (by decide)) (.cons (triangle_adj 0 1 2 (by decide)) .nil)

/-- The triangle has two distinct paths from `0` to `2`, so it is not acyclic. -/
private theorem triangle_not_isAcyclic : ¬ (Graph (triangle 0)).IsAcyclic := by
  intro h
  have hp : directWalk.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
  have hq : aroundWalk.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
  have := congrArg (fun r : (Graph (triangle 0)).Path 0 2 => r.1.support)
    ((h.subsingleton_path 0 2).elim ⟨directWalk, hp⟩ ⟨aroundWalk, hq⟩)
  change directWalk.support = aroundWalk.support at this
  exact absurd this (by decide)

/-- The path `0 - 1 - 2` is already acyclic: accepted with `K = 0`. -/
example : feedbackVertexSetDec
    (bitEncode ((3, [(0, 1), (1, 2)], 0) : FeedbackVertexSetInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 0) : FeedbackVertexSetInstance) := by
    unfold WellFormed; decide
  have hf : FeedbackVertexSetFeasible ((3, [(0, 1), (1, 2)], 0) : FeedbackVertexSetInstance) :=
    ⟨∅, le_rfl, path_isAcyclic.induce _⟩
  simp [feedbackVertexSetDec, bitDecode_bitEncode, hw, hf]

/-- Removing vertex `0` from the triangle leaves the edge `{1, 2}`: accepted with `K = 1`. -/
example : feedbackVertexSetDec (bitEncode (triangle 1)) = true := by
  have hw : WellFormed (triangle 1) := by unfold WellFormed; decide
  have hle : (Graph (triangle 1)).induce (↑({0}ᶜ : Finset (Fin 3)) : Set (Fin 3)) ≤
      (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).induce
        (↑({0}ᶜ : Finset (Fin 3)) : Set (Fin 3)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h ⊢
    simp only [Finset.coe_compl, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_singleton_iff] at ha hb
    fin_cases a <;> fin_cases b <;> simp_all
  have hf : FeedbackVertexSetFeasible (triangle 1) :=
    ⟨{0}, by decide, (path_isAcyclic.induce _).anti hle⟩
  simp [feedbackVertexSetDec, bitDecode_bitEncode, hw, hf]

/-- With `K = 0` nothing may be removed, and the triangle is a cycle: the well-formed instance
is rejected. -/
example : feedbackVertexSetDec (bitEncode (triangle 0)) = false := by
  have hw : WellFormed (triangle 0) := by unfold WellFormed; decide
  have hf : ¬ FeedbackVertexSetFeasible (triangle 0) := by
    rintro ⟨S, hS, hacyc⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by simpa using hS)
    subst hS0
    exact triangle_not_isAcyclic (hacyc.comap
      ⟨fun v => ⟨v, by simp⟩, fun h => h⟩ fun _ _ h => congrArg Subtype.val h)
  simp [feedbackVertexSetDec, bitDecode_bitEncode, hw, hf]

/-- A self-loop is malformed, although the graph drops it and is acyclic. -/
example : FeedbackVertexSetFeasible ((1, [(0, 0)], 0) : FeedbackVertexSetInstance) ∧
    ¬ WellFormed ((1, [(0, 0)], 0) : FeedbackVertexSetInstance) := by
  refine ⟨⟨∅, le_rfl, ?_⟩, by unfold WellFormed; decide⟩
  refine SimpleGraph.IsAcyclic.anti (G' := ⊥) (fun a b h => ?_) SimpleGraph.isAcyclic_bot
  exact absurd (Subtype.ext (Subsingleton.elim (α := Fin 1) a.1 b.1)) h.ne

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0) : FeedbackVertexSetInstance) := by
  unfold WellFormed; decide

/-- An endpoint outside the vertex set is malformed. -/
example : ¬ WellFormed ((2, [(0, 2)], 0) : FeedbackVertexSetInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feedbackVertexSetDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
