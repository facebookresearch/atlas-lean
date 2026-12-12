/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import CSLibExt.Algorithms.Lean.Random.KargerMinCut

/-!
# Cuts that respect a spanning tree

Defines the Boolean cut boundary and proves its spanning-tree characterization:
nontrivial cuts cross a tree edge, boundaries determine cuts up to complementation,
and one or two tree edges are realized by an incident component after deletion.

Sources: David R. Karger, "Minimum Cuts in Near-Linear Time", JACM (2000),
https://arxiv.org/abs/cs/9812007; Pawel Gawrychowski, Shay Mozes, and Oren Weimann,
"Minimum Cut in O(m log^2 n) Time", ICALP (2020), https://arxiv.org/abs/1911.01145.
-/

@[expose] public section

namespace MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted

open Cslib.Algorithms.Lean.Karger

/-- The undirected edges of `G` crossing the Boolean vertex partition `X`. -/
noncomputable def boundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : V → Bool) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ u v, e = s(u, v) ∧ X u ≠ X v

private lemma mem_boundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : V → Bool) (u v : V) :
    s(u, v) ∈ boundary G X ↔ G.Adj u v ∧ X u ≠ X v := by
  classical
  simp only [boundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨h, a, b, he, hab⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h, hab⟩
    · exact ⟨h, hab.symm⟩
  · rintro ⟨h, hne⟩
    exact ⟨h, u, v, rfl, hne⟩

private lemma reachable_invariant {V : Type*} (G : SimpleGraph V) (P : V → Prop)
    (hP : ∀ u v, G.Adj u v → (P u ↔ P v)) {u v : V} (h : G.Reachable u v) :
    P u ↔ P v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons ha p ih => exact (hP _ _ ha).trans ih

private lemma boundary_unique {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (X Y : V → Bool) :
    boundary G X = boundary G Y ↔ X = Y ∨ X = fun v => !(Y v) := by
  classical
  constructor
  · intro h
    have hp : ∀ u v, G.Adj u v → (X u = Y u ↔ X v = Y v) := by
      intro u v ha
      have he : (X u ≠ X v) ↔ (Y u ≠ Y v) := by
        have := Finset.ext_iff.mp h s(u, v)
        simpa only [mem_boundary, ha, true_and] using this
      cases hxu : X u <;> cases hxv : X v <;>
        cases hyu : Y u <;> cases hyv : Y v <;> simp_all
    obtain ⟨r⟩ := hc.nonempty
    by_cases hr : X r = Y r
    · left
      funext v
      exact (reachable_invariant G (fun v => X v = Y v) hp (hc r v)).mp hr
    · right
      funext v
      apply Bool.eq_not_iff.mpr
      exact fun hv => hr ((reachable_invariant G (fun v => X v = Y v) hp (hc r v)).mpr hv)
  · rintro (rfl | rfl)
    · rfl
    · ext e
      induction e using Sym2.ind with
      | h u v => cases hu : Y u <;> cases hv : Y v <;> simp [mem_boundary, hu, hv]

private lemma boundary_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (st : State V) (X : V → Bool) (hX : IsCut st X) :
    (boundary G X).Nonempty := by
  classical
  obtain ⟨⟨u, _, hu⟩, v, _, hv⟩ := hX
  by_contra hn
  have hp : ∀ a b, G.Adj a b → (X a = true ↔ X b = true) := by
    intro a b ha
    have he : X a = X b := by
      by_contra he
      exact hn ⟨s(a, b), (mem_boundary G X a b).mpr ⟨ha, he⟩⟩
    rw [he]
  have := (reachable_invariant G (fun a => X a = true) hp (hc u v)).mp hu
  simp_all

private lemma orient_edge {V : Type*} (H : SimpleGraph V)
    (C : H.ConnectedComponent) (a b : V) (hn : ¬H.Reachable a b)
    (hi : a ∈ C.supp ∨ b ∈ C.supp) :
    ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ s(a, b) = s(u, v) := by
  rcases hi with ha | hb
  · exact ⟨a, ha, b, fun hb => hn (C.reachable_of_mem_supp ha hb), rfl⟩
  · exact ⟨b, hb, a, fun ha => hn (C.reachable_of_mem_supp ha hb), Sym2.eq_swap⟩

private lemma common_component {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    (a b c d : V) :
    ∃ C : (G.deleteEdges {s(a, b), s(c, d)}).ConnectedComponent,
      (a ∈ C.supp ∨ b ∈ C.supp) ∧ (c ∈ C.supp ∨ d ∈ C.supp) := by
  classical
  let H := G.deleteEdges {s(a, b), s(c, d)}
  let P := fun v => H.Reachable a v ∨ H.Reachable b v
  change ∃ C : H.ConnectedComponent,
    (a ∈ C.supp ∨ b ∈ C.supp) ∧ (c ∈ C.supp ∨ d ∈ C.supp)
  by_contra hn
  have hnot (v : V) (hv : v = c ∨ v = d) : ¬P v := by
    intro hp
    apply hn
    refine ⟨H.connectedComponentMk v, ?_, ?_⟩
    · simpa only [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq] using (hp : H.Reachable a v ∨ H.Reachable b v)
    · rcases hv with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
  have hPa : P a := Or.inl .rfl
  have hPb : P b := Or.inr .rfl
  have hp : ∀ u v, G.Adj u v → (P u ↔ P v) := by
    intro u v huv
    by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true hPa hPb
      · exact iff_of_true hPb hPa
    by_cases hf : s(u, v) = s(c, d)
    · rcases Sym2.eq_iff.mp hf with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
        exact iff_of_false (hnot c (Or.inl rfl)) (hnot d (Or.inr rfl))
      · rw [hu, hv]
        exact iff_of_false (hnot d (Or.inr rfl)) (hnot c (Or.inl rfl))
    have hh : H.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, by simp [he, hf]⟩
    exact ⟨fun h => h.elim (fun h => Or.inl (h.trans hh.reachable))
      (fun h => Or.inr (h.trans hh.reachable)),
      fun h => h.elim (fun h => Or.inl (h.trans hh.symm.reachable))
        (fun h => Or.inr (h.trans hh.symm.reachable))⟩
  exact hnot c (Or.inl rfl) ((reachable_invariant G P hp (hc a c)).mp hPa)

private lemma incident_component {V : Type*} (G : SimpleGraph V) (ht : G.IsTree)
    (F : Finset (Sym2 V)) (hF : (↑F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hcard : F.card = 1 ∨ F.card = 2) :
    ∃ C : (G.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
      ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v) := by
  classical
  have hn (a b : V) (he : s(a, b) ∈ F) :
      ¬(G.deleteEdges (↑F : Set (Sym2 V))).Reachable a b := by
    have hb := SimpleGraph.isAcyclic_iff_forall_isBridge.mp ht.isAcyclic (hF he)
    intro h
    exact (SimpleGraph.isBridge_iff.mp hb)
      (h.mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr he)))
  rcases hcard with hcard | hcard
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
    induction e using Sym2.ind with
    | h a b =>
      refine ⟨(G.deleteEdges
        (↑({s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V))).connectedComponentMk a, ?_⟩
      intro e he
      have heq : e = s(a, b) := Finset.mem_singleton.mp he
      subst e
      exact orient_edge _ _ a b (hn a b (by simp)) (Or.inl (by simp))
  · obtain ⟨e, f, _, rfl⟩ := Finset.card_eq_two.mp hcard
    induction e using Sym2.ind with
    | h a b =>
      induction f using Sym2.ind with
      | h c d =>
        obtain ⟨C, hab, hcd⟩ := common_component G ht.connected a b c d
        have hsets : (↑({s(a, b), s(c, d)} : Finset (Sym2 V)) : Set (Sym2 V)) =
            {s(a, b), s(c, d)} := by simp
        rw [hsets] at hn ⊢
        refine ⟨C, ?_⟩
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact orient_edge _ C a b (hn a b (by simp)) hab
        · have heq := Finset.mem_singleton.mp he
          subst e
          exact orient_edge _ C c d (hn c d (by simp)) hcd

private lemma component_cut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (st : State V) (hverts : ∀ v : V, v ∈ st.verts)
    (F : Finset (Sym2 V)) (hF : (↑F : Set (Sym2 V)) ⊆ G.edgeSet) (hne : F.Nonempty)
    (C : (G.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent)
    (hi : ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v)) :
    ∃ X : V → Bool, IsCut st X ∧ boundary G X = F ∧ {v : V | X v = true} = C.supp := by
  classical
  let X := fun v => decide (v ∈ C.supp)
  have htrue (v : V) : X v = true ↔ v ∈ C.supp := by simp [X]
  have hfalse (v : V) : X v = false ↔ v ∉ C.supp := by simp [X]
  obtain ⟨e, he⟩ := hne
  obtain ⟨u, hu, v, hv, _⟩ := hi e he
  refine ⟨X, ⟨⟨u, hverts u, (htrue u).mpr hu⟩,
    ⟨v, hverts v, (hfalse v).mpr hv⟩⟩, ?_, by ext v; exact htrue v⟩
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_boundary]
    constructor
    · rintro ⟨hab, hxab⟩
      by_contra he
      have ha : (G.deleteEdges (↑F : Set (Sym2 V))).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hab, he⟩
      have hm := C.mem_supp_congr_adj ha
      exact hxab (by simp only [X, hm])
    · intro he
      obtain ⟨u, hu, v, hv, heq⟩ := hi s(a, b) he
      refine ⟨G.mem_edgeSet.mp (hF he), ?_⟩
      have hxu := (htrue u).mpr hu
      have hxv := (hfalse v).mpr hv
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rw [ha, hb] <;> simp [hxu, hxv]

-- The frozen statement carries a [DecidableEq V] binder that this proof does not use.
set_option linter.unusedDecidableInType false in
/-- In a finite connected undirected graph, a cut is determined up to complementation by
its crossing spanning-tree edges, and every nontrivial cut crosses at least one tree edge.
Every set of one or two tree edges determines exactly one cut up to complementation.
A representative is a component after deleting those edges, incident to every deleted edge:
for one edge this is a component of its deletion; for two edges this is the middle component.
`KRespects` and `IsMinimumTwoRespectingCutWeight` give the associated respect bound and
weighted optimization problem.

Finiteness and nonnegative real edge weights in the optimization definition follow the
finite weighted-graph setting of the sources. The valid multigraph state lists all vertices
and has exactly the graph's undirected edge support; repeated or reversed entries do not
change `IsCut`. No existence of a minimum is asserted for a graph with no nontrivial cuts.

Sources: David R. Karger, "Minimum Cuts in Near-Linear Time", JACM (2000),
https://arxiv.org/abs/cs/9812007; Pawel Gawrychowski, Shay Mozes, and Oren Weimann,
"Minimum Cut in O(m log^2 n) Time", ICALP (2020), https://arxiv.org/abs/1911.01145. -/
public theorem treeCut_characterization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconnected : G.Connected) (T : G.Subgraph)
    (hspanning : MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.IsSpanningTree T)
    (st : State V) (hvalid : st.Valid) (hverts : ∀ v : V, v ∈ st.verts)
    (hedges : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ st.edges ∨ (v, u) ∈ st.edges) :
    (∀ X : V → Bool, IsCut st X → (boundary T.spanningCoe X).Nonempty) ∧
    (∀ X Y : V → Bool, IsCut st X → IsCut st Y →
      (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔
        X = Y ∨ X = fun v => !(Y v))) ∧
    (∀ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ T.edgeSet →
      (F.card = 1 ∨ F.card = 2) →
      ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
        (∀ Y : V → Bool, IsCut st Y → boundary T.spanningCoe Y = F →
          Y = X ∨ Y = fun v => !(X v)) ∧
        ∃ C : (T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
          {v : V | X v = true} = C.supp ∧
          ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v))
    := by
  classical
  have _ := hconnected
  have _ := hvalid
  have _ := hedges
  have ht : T.spanningCoe.IsTree :=
    (T.spanningCoeEquivCoeOfSpanning hspanning.1).isTree_iff.mpr hspanning.2
  refine ⟨fun X hX => boundary_nonempty _ ht.connected st X hX,
    fun X Y _ _ => boundary_unique _ ht.connected X Y, ?_⟩
  intro F hF hcard
  have hF' : (↑F : Set (Sym2 V)) ⊆ T.spanningCoe.edgeSet := hF
  obtain ⟨C, hi⟩ := incident_component T.spanningCoe ht F hF' hcard
  have hne : F.Nonempty := Finset.card_pos.mp (by rcases hcard with h | h <;> omega)
  obtain ⟨X, hX, hb, hs⟩ := component_cut T.spanningCoe st hverts F hF' hne C hi
  refine ⟨X, hX, hb, ?_, C, hs, hi⟩
  intro Y _ hY
  exact (boundary_unique _ ht.connected Y X).mp (hY.trans hb.symm)

end MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted
