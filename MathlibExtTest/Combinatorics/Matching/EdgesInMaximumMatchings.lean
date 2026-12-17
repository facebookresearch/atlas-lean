/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import MathlibExt.Combinatorics.Matching.EdgesInMaximumMatchings

/-! Concrete witnesses and exclusions for the classification of maximum-matching edges. -/

open SimpleGraph MathlibExt.Combinatorics.Matching

namespace EdgesInMaximumMatchingsTests

private lemma matching_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : 2 * M.edgeSet.ncard ≤ Fintype.card V := by
  classical
  let K := M.spanningCoe
  have hone (x : V) : K.degree x ≤ 1 := by
    rw [← K.card_neighborFinset_eq_degree, Finset.card_le_one]
    exact fun y hy z hz => hM.eq_of_adj_left ((K.mem_neighborFinset x y).mp hy)
      ((K.mem_neighborFinset x z).mp hz)
  have hsum := K.sum_degrees_eq_twice_card_edges
  rw [K.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Subgraph.edgeSet_spanningCoe] at hsum
  rw [← hsum]
  simpa using Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hone x)

private abbrev G₃ : SimpleGraph (Fin 3) := ⊤
private abbrev G₄ : SimpleGraph (Fin 4) := cycleGraph 4

private lemma adj01₃ : G₃.Adj 0 1 := by decide
private lemma adj12₃ : G₃.Adj 1 2 := by decide
private lemma adj01₄ : G₄.Adj 0 1 := by decide
private lemma adj12₄ : G₄.Adj 1 2 := by decide
private lemma adj23₄ : G₄.Adj 2 3 := by decide
private lemma adj30₄ : G₄.Adj 3 0 := by decide

private abbrev M₃ : G₃.Subgraph := G₃.subgraphOfAdj adj12₃
private abbrev M₄ : G₄.Subgraph := G₄.subgraphOfAdj adj01₄ ⊔ G₄.subgraphOfAdj adj23₄

private lemma max₃ : IsMaximumMatching G₃ M₃ := by
  refine ⟨Subgraph.IsMatching.subgraphOfAdj adj12₃, fun N hN => ?_⟩
  have h := matching_bound hN
  simp only [Fintype.card_fin] at h
  simp only [M₃, edgeSet_subgraphOfAdj, Set.ncard_singleton]
  omega

private lemma pair_max₄ {G : SimpleGraph (Fin 4)} (h01 : G.Adj 0 1) (h23 : G.Adj 2 3) :
    IsMaximumMatching G (G.subgraphOfAdj h01 ⊔ G.subgraphOfAdj h23) := by
  refine ⟨(Subgraph.IsMatching.subgraphOfAdj h01).sup (Subgraph.IsMatching.subgraphOfAdj h23)
    ?_, fun N hN => ?_⟩
  · rw [support_subgraphOfAdj, support_subgraphOfAdj, Set.disjoint_left]
    decide
  · have h := matching_bound hN
    simp only [Fintype.card_fin] at h
    rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj]
    change N.edgeSet.ncard ≤ ({s((0 : Fin 4), 1), s(2, 3)} : Set _).ncard
    rw [Set.ncard_pair (by decide : s((0 : Fin 4), 1) ≠ s(2, 3))]
    omega

/-- Flipping the two-edge path from `0` adds `01` and removes `12`.
The terminal vertex `2` is matched in the starting matching. -/
example : (∃ N : G₃.Subgraph, IsMaximumMatching G₃ N ∧ s(0, 1) ∈ N.edgeSet) ∧
    (∃ N : G₃.Subgraph, IsMaximumMatching G₃ N ∧ s(0, 1) ∉ N.edgeSet) := by
  apply (mem_some_but_not_all_maximum_matchings_iff G₃ M₃ max₃ _
    ((SimpleGraph.mem_edgeSet G₃).mpr adj01₃)).2
  let p : G₃.Walk 0 2 := .cons adj01₃ (.cons adj12₃ .nil)
  refine Or.inl ⟨0, 2, p, Walk.IsPath.mk' (by decide), by decide, ⟨1, rfl⟩, ?_, ?_, ?_⟩
  · simp [M₃, subgraphOfAdj_verts, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide]
  · simp [p]
  · simp [p, M₃, edgeSet_subgraphOfAdj, List.isChain_cons_cons,
      show s((0 : Fin 3), 1) ≠ s(1, 2) by decide]

/-- Flipping a square can remove a matched edge even though the matching is perfect. -/
example : (∃ N : G₄.Subgraph, IsMaximumMatching G₄ N ∧ s(0, 1) ∉ N.edgeSet) := by
  have h := mem_some_but_not_all_maximum_matchings_iff G₄ M₄ (pair_max₄ adj01₄ adj23₄) _
    ((SimpleGraph.mem_edgeSet G₄).mpr adj01₄)
  apply And.right (h.mpr ?_)
  let p : G₄.Walk 1 0 := .cons adj12₄ (.cons adj23₄ (.cons adj30₄ .nil))
  let c : G₄.Walk 0 0 := .cons adj01₄ p
  refine Or.inr ⟨0, c, (Walk.cons_isCycle_iff p adj01₄).mpr
    ⟨Walk.IsPath.mk' (by decide), by decide⟩, ⟨2, rfl⟩, ?_, ?_⟩
  · simp [c]
  · simp only [c, p, Walk.edges_cons, Walk.edges_nil, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true,
      M₄, Subgraph.edgeSet_sup, Set.mem_union, edgeSet_subgraphOfAdj, Set.mem_singleton_iff]
    have h₁ : s((1 : Fin 4), 2) ≠ s(0, 1) := by decide
    have h₂ : s((1 : Fin 4), 2) ≠ s(2, 3) := by decide
    have h₃ : s((3 : Fin 4), 0) ≠ s(0, 1) := by decide
    have h₄ : s((3 : Fin 4), 0) ≠ s(2, 3) := by decide
    simp [h₁, h₂, h₃, h₄]

-- The forward implication must produce a free-start path, not a cycle, in a three-vertex line.
example : ∃ (u v : Fin 3) (p : (pathGraph 3).Walk u v),
    p.IsPath ∧ 0 < p.length ∧ Even p.length ∧
      u ∉ ((pathGraph 3).subgraphOfAdj (show (pathGraph 3).Adj 1 2 from
        pathGraph_adj.mpr (Or.inl rfl))).verts ∧ s(0, 1) ∈ p.edges := by
  have h01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have h12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
  let N₁ := (pathGraph 3).subgraphOfAdj h01
  let N₂ := (pathGraph 3).subgraphOfAdj h12
  have hmax (N : (pathGraph 3).Subgraph) (hN : N.IsMatching) (h : N.edgeSet.ncard = 1) :
      IsMaximumMatching (pathGraph 3) N := by
    refine ⟨hN, fun K hK => ?_⟩
    have hb := matching_bound hK
    rw [Fintype.card_fin] at hb
    omega
  have hN₁ := hmax N₁ (Subgraph.IsMatching.subgraphOfAdj h01) (by simp [N₁])
  have hN₂ := hmax N₂ (Subgraph.IsMatching.subgraphOfAdj h12) (by simp [N₂])
  have he := (SimpleGraph.mem_edgeSet (pathGraph 3)).mpr h01
  rcases (mem_some_but_not_all_maximum_matchings_iff (pathGraph 3) N₂ hN₂ _ he).mp
      ⟨⟨N₁, hN₁, by simp [N₁]⟩, ⟨N₂, hN₂, by simp [N₂]⟩⟩ with
    ⟨u, v, p, hp, hpos, heven, hfree, hep, -⟩ | ⟨u, c, hc, -⟩
  · exact ⟨u, v, p, hp, hpos, heven, hfree, hep⟩
  · exact (isAcyclic_pathGraph 3 c hc).elim

-- Every maximum matching of the four-vertex line must use the edge `01`, and none can use `12`.
private lemma line₄_middle_not_mem {N : (pathGraph 4).Subgraph}
    (hm : IsMaximumMatching (pathGraph 4) N) : s(1, 2) ∉ N.edgeSet := by
  intro he
  have hadj := Subgraph.mem_edgeSet.mp he
  have hone : N.edgeSet ⊆ {s(1, 2)} := by
    intro e h
    obtain ⟨a, b⟩ := e
    have hab := Subgraph.mem_edgeSet.mp h
    have hcases : ∀ x y : Fin 4, (pathGraph 4).Adj x y →
        s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) := by
      simp only [pathGraph_adj]
      decide
    rcases hcases _ _ hab.adj_sub with heq | heq | heq
    · have h01 := (Subgraph.adj_congr_of_sym2 heq).mp hab
      have hbad := hm.isMatching.eq_of_adj_left h01.symm hadj
      exact (by decide : (0 : Fin 4) ≠ 2) hbad |>.elim
    · exact heq
    · have h23 := (Subgraph.adj_congr_of_sym2 heq).mp hab
      have hbad := hm.isMatching.eq_of_adj_left hadj.symm h23
      exact (by decide : (1 : Fin 4) ≠ 3) hbad |>.elim
  have hb := Set.ncard_le_ncard hone
  simp only [Set.ncard_singleton] at hb
  have h01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have h23 : (pathGraph 4).Adj 2 3 := pathGraph_adj.mpr (Or.inl rfl)
  have hn := hm.ncard_eq (pair_max₄ h01 h23)
  rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj] at hn
  change N.edgeSet.ncard = ({s((0 : Fin 4), 1), s(2, 3)} : Set _).ncard at hn
  rw [Set.ncard_pair (by decide : s((0 : Fin 4), 1) ≠ s(2, 3))] at hn
  omega

-- Applying the characterization to the excluded middle edge rules out both kinds of witness.
example :
    let h01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
    let h23 : (pathGraph 4).Adj 2 3 := pathGraph_adj.mpr (Or.inl rfl)
    let M := (pathGraph 4).subgraphOfAdj h01 ⊔ (pathGraph 4).subgraphOfAdj h23
    ¬ ((∃ (u v : Fin 4) (p : (pathGraph 4).Walk u v),
      p.IsPath ∧ 0 < p.length ∧ Even p.length ∧ u ∉ M.verts ∧ s(1, 2) ∈ p.edges ∧
        p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) ∨
      (∃ (u : Fin 4) (c : (pathGraph 4).Walk u u),
        c.IsCycle ∧ Even c.length ∧ s(1, 2) ∈ c.edges ∧
          (c.edges ++ c.edges.take 1).IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet)))) := by
  dsimp only
  intro h
  obtain ⟨⟨N, hN, heN⟩, -⟩ :=
    (mem_some_but_not_all_maximum_matchings_iff (pathGraph 4) _
      (pair_max₄ (pathGraph_adj.mpr (Or.inl rfl)) (pathGraph_adj.mpr (Or.inl rfl))) s(1, 2)
      (SimpleGraph.mem_edgeSet _ |>.mpr (pathGraph_adj.mpr (Or.inl rfl)))).mpr h
  exact line₄_middle_not_mem hN heN

-- The unique edge is included even though no maximum matching omits it.
example :
    ∃ N : (pathGraph 2).Subgraph, IsMaximumMatching (pathGraph 2) N ∧ s(0, 1) ∈ N.edgeSet := by
  have h01 : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  let M := (pathGraph 2).subgraphOfAdj h01
  have hM : IsMaximumMatching (pathGraph 2) M := by
    refine ⟨Subgraph.IsMatching.subgraphOfAdj h01, fun N hN => ?_⟩
    have hb := matching_bound hN
    simp only [Fintype.card_fin] at hb
    simp only [M, edgeSet_subgraphOfAdj, Set.ncard_singleton]
    omega
  exact (mem_some_maximum_matching_iff _ M hM _ (SimpleGraph.mem_edgeSet _ |>.mpr h01)).mpr
    (Or.inl (by simp [M, edgeSet_subgraphOfAdj]))

-- A free-start alternating path includes an edge outside the chosen matching.
example : ∃ N : G₃.Subgraph, IsMaximumMatching G₃ N ∧ s(0, 1) ∈ N.edgeSet := by
  apply (mem_some_maximum_matching_iff G₃ M₃ max₃ _
    ((SimpleGraph.mem_edgeSet G₃).mpr adj01₃)).mpr
  let p : G₃.Walk 0 2 := .cons adj01₃ (.cons adj12₃ .nil)
  refine Or.inr (Or.inl
    ⟨0, 2, p, Walk.IsPath.mk' (by decide), by decide, ⟨1, rfl⟩, ?_, ?_, ?_⟩)
  · simp [M₃, subgraphOfAdj_verts, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide]
  · simp [p]
  · simp [p, M₃, edgeSet_subgraphOfAdj, List.isChain_cons_cons,
      show s((0 : Fin 3), 1) ≠ s(1, 2) by decide]

-- For the excluded middle edge, neither membership nor an alternating witness is possible.
example :
    let h01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
    let h23 : (pathGraph 4).Adj 2 3 := pathGraph_adj.mpr (Or.inl rfl)
    let M := (pathGraph 4).subgraphOfAdj h01 ⊔ (pathGraph 4).subgraphOfAdj h23
    ¬ (s(1, 2) ∈ M.edgeSet ∨
      (∃ (u v : Fin 4) (p : (pathGraph 4).Walk u v),
        p.IsPath ∧ 0 < p.length ∧ Even p.length ∧ u ∉ M.verts ∧ s(1, 2) ∈ p.edges ∧
          p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) ∨
      (∃ (u : Fin 4) (c : (pathGraph 4).Walk u u),
        c.IsCycle ∧ Even c.length ∧ s(1, 2) ∈ c.edges ∧
          (c.edges ++ c.edges.take 1).IsChain
            (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet)))) := by
  dsimp only
  intro h
  obtain ⟨N, hN, heN⟩ :=
    (mem_some_maximum_matching_iff (pathGraph 4) _
      (pair_max₄ (pathGraph_adj.mpr (Or.inl rfl)) (pathGraph_adj.mpr (Or.inl rfl))) s(1, 2)
      (SimpleGraph.mem_edgeSet _ |>.mpr (pathGraph_adj.mpr (Or.inl rfl)))).mpr h
  exact line₄_middle_not_mem hN heN

end EdgesInMaximumMatchingsTests
