/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeSplitGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
set_option synthInstance.maxSize 4096 in
/-- The 4-cycle `0 - 1 - 2 - 3 - 0` is not a split graph: a clique of it has at most two
vertices, which are adjacent, and the two others are then adjacent too. -/
private theorem c4_not_split :
    ¬ DominatingSetSplitGraphs.IsSplitGraph
      (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]) := by
  rintro ⟨C, hc, hi⟩
  have hadj : ∀ u v : Fin 4, (Cslib.Complexity.Karp.edgeGraph 4
      [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  have hc' : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)])) :=
    fun u hu v hv huv => (hadj u v).1 (hc hu hv huv)
  have hi' : ∀ u ∉ C, ∀ v ∉ C, u ≠ v → ¬ (u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)])) :=
    fun u hu v hv huv h => hi (by simpa using hu) (by simpa using hv) huv ((hadj u v).2 h)
  clear hc hi hadj
  revert hc' hi'
  revert C
  decide

/-- The single edge `{0, 1}` of weight `1` with both ends as terminals and the budget `K`. -/
private abbrev edge (K : ℕ) : SteinerTreeInstance := (2, [(0, 1, 1)], [0, 1], K)

private theorem edge_adj (K : ℕ) : (SteinerTree.Graph (edge K) (edge K).2.1).Adj 0 1 := by
  simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]

/-- On `Fin n` the two split-graph predicates agree. -/
example (G : SimpleGraph (Fin 4)) : IsSplitGraph G ↔ DominatingSetSplitGraphs.IsSplitGraph G :=
  isSplitGraph_iff_dominatingSetSplitGraphs G

/-- The single edge is a connected split graph (the clique `{0}` and the independent `{1}`), and
its edge, of weight `1`, joins the terminals: accepted with the budget `1`. -/
example : steinerTreeSplitGraphsDec (bitEncode (edge 1)) = true := by
  have hconn : (SteinerTree.Graph (edge 1) (edge 1).2.1).Connected := by
    have h := edge_adj 1
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun v => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h.reachable
  have hsplit : IsSplitGraph (SteinerTree.Graph (edge 1) (edge 1).2.1) := by
    refine ⟨{0}, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx hy
    fin_cases x <;> fin_cases y <;> simp_all
  have hw : WellFormed (edge 1) :=
    ⟨by unfold SteinerTree.WellFormed; decide, by decide, hconn, hsplit⟩
  have hf : SteinerTreeFeasible (edge 1) := by
    refine ⟨[(0, 1, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩
    intro a ha ha' b hb hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have h := edge_adj 1
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact h.reachable
    · exact h.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The budget `0` cannot pay for the edge joining the two terminals: a well-formed
no-instance. -/
example : steinerTreeSplitGraphsDec (bitEncode (edge 0)) = false := by
  have hf : ¬ SteinerTreeFeasible (edge 0) := by
    rintro ⟨T, hT, hsum, -, hreach⟩
    have hr := hreach 0 (by simp) (by decide) 1 (by simp) (by decide)
    have hT' : T = [] := by
      rcases List.sublist_singleton.1 hT with rfl | rfl
      · rfl
      · exact absurd hsum (by decide)
    subst hT'
    obtain ⟨p⟩ := hr
    cases p with
    | cons h _ => simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, hf]

/-- The 4-cycle with unit weights is connected but not a split graph, so it is malformed. -/
example : ¬ WellFormed ((4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)], [0, 2], 2) :
    SteinerTreeInstance) := fun h =>
  c4_not_split ((isSplitGraph_iff_dominatingSetSplitGraphs _).1 h.2.2.2)

/-- Every edge must have weight `1`. -/
example : ¬ WellFormed ((2, [(0, 1, 2)], [0, 1], 2) : SteinerTreeInstance) := fun h =>
  absurd (h.2.1 (0, 1, 2) (by simp)) (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreeSplitGraphsDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeSplitGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs
