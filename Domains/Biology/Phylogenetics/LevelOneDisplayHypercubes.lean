/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.DisplaySwitchings
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.SimpleGraph.MissingEdgeCycle

/-!
# Induced hypercubes of level-one phylogenetic networks

Every non-trivial reticulation has three labelled witnesses that detect its chosen parent, even
on a cycle with a shortcut. Distinct cycles are separated by a bridge. Rooted triples on one
side change inside its pendant subtree; triples on the other side still change after contracting
that subtree. Hence two non-trivial changes cannot be made by one rSPR move. Triangle choices
are invisible, so the remaining independent Boolean coordinates give a graph isomorphism.
-/

@[expose] public section

open SimpleGraph MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

namespace Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

private abbrev Reach (s : N.Switching) := Relation.ReflTransGen (N.switchedDigraph s).Adj

/-- A finite rooted binary network (in the simple-digraph convention) has **level one** if it
has no parallel arcs and any two underlying simple cycles sharing a vertex have the same edges.
The test uses edge sets, not based walks, so reversing a traversal or changing its start does
not create another cycle.

Sources: J. Döcker, S. Linz and C. Semple, arXiv:2211.06549, §2, level-1 networks. -/
def IsLevelOne : Prop :=
  Function.Injective (fun e => (N.src e, N.tgt e)) ∧
    ∀ ⦃a b⦄ (p : N.toGraph.toSimpleGraph.Walk a a) (q : N.toGraph.toSimpleGraph.Walk b b),
      p.IsCycle → q.IsCycle → (∃ v, v ∈ p.support ∧ v ∈ q.support) →
      ∀ e, e ∈ p.edges ↔ e ∈ q.edges

/-- A reticulation lies on a non-trivial cycle when an underlying simple cycle through the vertex
has at least four edges (equivalently, four distinct vertices). In a level-1 network its cycle
is unique up to its edge set. This predicate does not count triangles.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, just before Observation 5.2. -/
def IsNontrivialReticulation (r : N.Reticulation) : Prop :=
  ∃ a, ∃ p : N.toGraph.toSimpleGraph.Walk a a,
    p.IsCycle ∧ (⟨r.1, trivial⟩ : N.toGraph.vertexSet) ∈ p.support ∧ 4 ≤ p.length

/-- In a finite rooted binary level-1 network, an underlying edge incident with a vertex of a
simple cycle but not belonging to that cycle is a bridge. The edge can therefore separate a
pendant component even when that component contains further reticulations.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2, 5; derived here from cycle disjointness. -/
theorem IsLevelOne.isBridge_of_incident_cycle {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne)
    {a v w} (p : N.toGraph.toSimpleGraph.Walk a a) (hp : p.IsCycle) (hv : v ∈ p.support)
    (hvw : N.toGraph.toSimpleGraph.Adj v w) (hoff : s(v, w) ∉ p.edges) :
    N.toGraph.toSimpleGraph.IsBridge s(v, w) := by
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem
    (N.toGraph.toSimpleGraph.mem_edgeSet.mpr hvw)).mpr
  intro b q hq he
  exact hoff ((hN.2 p q hp hq ⟨v, hv, q.fst_mem_support_of_mem_edges he⟩ _).mpr he)

private abbrev vertex (v : V) : N.toGraph.vertexSet := ⟨v, trivial⟩

private theorem undirected_adj {a b : V} (h : N.toDigraph.Adj a b) :
    N.toGraph.toSimpleGraph.Adj (N.vertex a) (N.vertex b) := by
  refine ⟨?_, ?_⟩
  · exact fun he => N.isAcyclic a (.single (show N.toDigraph.Adj a a by
      simpa only [← show a = b from congrArg Subtype.val he] using h))
  · obtain ⟨e, he, he'⟩ := h
    exact ⟨e, Or.inl ⟨he, he'⟩⟩

private theorem bridge_reach {u v : V} (huv : N.toDigraph.Adj u v)
    (hb : N.toGraph.toSimpleGraph.IsBridge s(N.vertex u, N.vertex v)) (s : N.Switching) (w : V) :
    N.Reach s v w ↔ (N.toGraph.toSimpleGraph.deleteEdges
      {s(N.vertex u, N.vertex v)}).Reachable (N.vertex v) (N.vertex w) := by
  let G := N.toGraph.toSimpleGraph
  let e := s(N.vertex u, N.vertex v)
  let side (w : V) := (G.deleteEdges {e}).Reachable (N.vertex v) (N.vertex w)
  have hv : side v := .rfl
  have hu : ¬ side u := fun h => (SimpleGraph.isBridge_iff.mp hb) h.symm
  have cross {a b : V} (h : N.toDigraph.Adj a b) : a = u ∧ b = v ∨ (side a ↔ side b) := by
    by_cases he : s(N.vertex a, N.vertex b) = e
    · rcases (Sym2.eq.trans Sym2.rel_iff).mp he with h' | h'
      · exact Or.inl ⟨congrArg Subtype.val h'.1, congrArg Subtype.val h'.2⟩
      · have ha : a = v := congrArg Subtype.val h'.1
        have hbb : b = u := congrArg Subtype.val h'.2
        subst a b
        exact (N.isAcyclic u ((Relation.TransGen.single huv).tail h)).elim
    · have hedge : (G.deleteEdges {e}).Adj (N.vertex a) (N.vertex b) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨N.undirected_adj h, he⟩
      exact Or.inr ⟨fun ha => ha.trans hedge.reachable, fun hbb => hbb.trans hedge.reachable.symm⟩
  have closed {a b : V} (h : N.toDigraph.Adj a b) : side a → side b := by
    rcases cross h with ⟨rfl, rfl⟩ | hh
    · exact fun _ => hv
    · exact hh.mp
  have stays {a b : V} (p : Relation.ReflTransGen N.toDigraph.Adj a b) (ha : side a) : side b := by
    induction p with
    | refl => exact ha
    | tail _ h ih => exact closed h ih
  have hroot : ¬ side N.root := fun hr => hu (stays (N.reflTransGen_root u) hr)
  have enter {b : V} (p : N.Reach s N.root b) : side b → N.Reach s v b := by
    induction p with
    | refl => exact fun hr => (hroot hr).elim
    | @tail a b _ h ih =>
      intro hbb
      rcases cross (N.switchedAdj_le s h) with ⟨_, he⟩ | h'
      · exact he ▸ .refl
      · exact (ih (h'.mpr hbb)).tail h
  exact ⟨fun hx => stays
    (Relation.ReflTransGen.mono (fun _ _ h => N.switchedAdj_le s h) _ _ hx) hv,
    enter ((N.switchedDigraph_isRootedTree s).2.2.2 w)⟩

/-- Let `u → v` be an arc of a finite rooted binary network whose underlying undirected edge is a
bridge. The cluster below `v` is independent of every reticulation choice: a label belongs to it
exactly when its leaf is reachable from `v` after the undirected bridge is deleted.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3 and proof of Lemma 5.5;
the bridge formulation is derived here. -/
theorem switchedCluster_eq_bridgeSide {u v : V} (huv : N.toDigraph.Adj u v)
    (hb : N.toGraph.toSimpleGraph.IsBridge s(⟨u, trivial⟩, ⟨v, trivial⟩)) (s : N.Switching) :
    N.switchedCluster s v = {x | (N.toGraph.toSimpleGraph.deleteEdges
      {s(⟨u, trivial⟩, ⟨v, trivial⟩)}).Reachable ⟨v, trivial⟩ ⟨N.leaf x, trivial⟩} := by
  exact Set.ext fun x => N.bridge_reach huv hb s (N.leaf x)

/-- A finite rooted binary network is **tree-child** if every vertex other than a labelled leaf
has a child of indegree one. Such a child is either a tree vertex or a leaf.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2, phylogenetic network classes. -/
def IsTreeChild : Prop := ∀ v, v ∉ Set.range N.leaf →
  ∃ w, N.toDigraph.Adj v w ∧ Nat.card {e // N.tgt e = w} = 1

/-- In a finite rooted binary tree-child network, each vertex `v` has at least one labelled
descendant which is still below `v` in *every* switching. Follow indegree-one children until
a leaf is reached; none of the arcs so traversed can be switched off.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3; derived here from tree-childness. -/
theorem IsTreeChild.exists_persistent_leaf {N : RootedBinaryNetwork X V E} (hN : N.IsTreeChild)
    (v : V) : ∃ x, ∀ s, x ∈ N.switchedCluster s v := by
  induction v using N.wellFounded_flip_adj.induction with
  | h v ih =>
    by_cases hv : v ∈ Set.range N.leaf
    · obtain ⟨x, rfl⟩ := hv
      exact ⟨x, fun _ => .refl⟩
    obtain ⟨w, hw, hcard⟩ := hN v hv
    obtain ⟨x, hx⟩ := ih w hw
    obtain ⟨e, he, he'⟩ := hw
    exact ⟨x, fun s => (hx s).head ⟨e, he, he', fun h => by omega⟩⟩

private theorem ancestor_full {s : N.Switching} {a b : V} (h : N.Reach s a b) :
    Relation.ReflTransGen N.toDigraph.Adj a b :=
  Relation.ReflTransGen.mono (fun _ _ h => N.switchedAdj_le s h) _ _ h

private theorem switched_incoming (s : N.Switching) (r : N.Reticulation) :
    (N.switchedDigraph s).Adj (N.src (s r).1) r.1 :=
  ⟨(s r).1, rfl, (s r).2, fun _ => rfl⟩

private theorem disjoint_switching_of_incomparable {p q : V}
    (hpq : ¬ Relation.ReflTransGen N.toDigraph.Adj p q)
    (hqp : ¬ Relation.ReflTransGen N.toDigraph.Adj q p) (s : N.Switching) :
    Disjoint (N.switchedCluster s p) (N.switchedCluster s q) := by
  intro A hA hB x hx
  exact (N.switchedAncestors_comparable s (hA hx) (hB hx)).elim
    (fun h => hpq (N.ancestor_full h)) (fun h => hqp (N.ancestor_full h))

-- Two clusters, rooted on the specified cycle, give three distinct membership signatures.
private def CrossesAt (s t : N.Switching) (S : Set V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ x y z : X,
    x ∈ N.switchedCluster s u ∧ x ∉ N.switchedCluster t v ∧
    y ∉ N.switchedCluster s u ∧ y ∈ N.switchedCluster t v ∧
    z ∈ N.switchedCluster s u ∧ z ∈ N.switchedCluster t v

private theorem crosses_swap {s t : N.Switching} {S : Set V} (h : N.CrossesAt s t S) :
    N.CrossesAt t s S := by
  obtain ⟨u, hu, v, hv, x, y, z, hx, hx', hy, hy', hz, hz'⟩ := h
  exact ⟨v, hv, u, hu, y, x, z, hy', hy, hx', hx, hz', hz⟩

private theorem ne_of_crosses {s t : N.Switching} {S : Set V} (h : N.CrossesAt s t S) :
    N.displayedClusters s ≠ N.displayedClusters t := by
  obtain ⟨u, _, v, _, x, y, z, hx, hx', hy, hy', hz, hz'⟩ := h
  intro he
  have hmem : N.switchedCluster t v ∈ N.displayedClusters s :=
    he ▸ (show N.switchedCluster t v ∈ N.displayedClusters t from ⟨⟨z, hz'⟩, v, rfl⟩)
  obtain ⟨_, w, hw⟩ := hmem
  rcases N.switchedAncestors_comparable s hz
    (show z ∈ N.switchedCluster s w from hw.symm ▸ hz') with
    h | h
  · exact hy (h.trans (show y ∈ N.switchedCluster s w from hw.symm ▸ hy'))
  · exact hx' (hw ▸ (show x ∈ N.switchedCluster s w from h.trans hx))

private theorem crosses_incomparable (hN : N.IsTreeChild) (s t : N.Switching) (r : N.Reticulation)
    {S : Set V} (hp : N.src (s r).1 ∈ S) (hq : N.src (t r).1 ∈ S)
    (hpq : ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src (s r).1) (N.src (t r).1))
    (hqp : ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src (t r).1) (N.src (s r).1)) :
    N.CrossesAt s t S := by
  let p := N.src (s r).1
  let q := N.src (t r).1
  obtain ⟨x, hx⟩ := hN.exists_persistent_leaf p
  obtain ⟨y, hy⟩ := hN.exists_persistent_leaf q
  obtain ⟨z, hz⟩ := hN.exists_persistent_leaf r.1
  have hdis := fun σ => Set.disjoint_left.mp (N.disjoint_switching_of_incomparable hpq hqp σ)
  exact ⟨p, hp, q, hq, x, y, z, hx s, hdis t (hx t), fun hm => hdis s hm (hy s), hy t,
    (hz s).head (N.switched_incoming s r), (hz t).head (N.switched_incoming t r)⟩

/-- Let two switchings of a finite rooted binary tree-child network choose incomparable parents
of the same reticulation: neither chosen parent reaches the other in the original network.
Their displayed trees have different cluster families, even if the switchings differ elsewhere.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3, maximum display sets of normal
networks; the local criterion is derived here using three persistent descendant leaves. -/
theorem displayedClusters_ne_of_incomparable_parents (hN : N.IsTreeChild) (s t : N.Switching)
    (r : N.Reticulation)
    (hpq : ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src (s r).1) (N.src (t r).1))
    (hqp : ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src (t r).1) (N.src (s r).1)) :
    N.displayedClusters s ≠ N.displayedClusters t := by
  exact N.ne_of_crosses (N.crosses_incomparable hN s t r (S := Set.univ) trivial trivial hpq hqp)

private abbrev underlyingEdge (e : E) := s(N.vertex (N.src e), N.vertex (N.tgt e))

private def switchedUndirected (s : N.Switching) : SimpleGraph N.toGraph.vertexSet :=
  SimpleGraph.fromRel (fun a b => (N.switchedDigraph s).Adj a.1 b.1)

private theorem switchedUndirected_le (s : N.Switching) :
    N.switchedUndirected s ≤ N.toGraph.toSimpleGraph := by
  rintro a b h
  rw [switchedUndirected, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact N.undirected_adj (N.switchedAdj_le s h)
  · exact (N.undirected_adj (N.switchedAdj_le s h)).symm

private theorem switchedUndirected_reachable (s : N.Switching) (a b : V) :
    (N.switchedUndirected s).Reachable (N.vertex a) (N.vertex b) := by
  have fromRoot (v : V) : (N.switchedUndirected s).Reachable (N.vertex N.root) (N.vertex v) := by
    induction (N.switchedDigraph_isRootedTree s).2.2.2 v with
    | refl => exact .rfl
    | @tail i j _ hij ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      rw [switchedUndirected, SimpleGraph.fromRel_adj]
      exact ⟨fun e => N.switched_adj_ne hij (congrArg Subtype.val e), .inl hij⟩
  exact (fromRoot a).symm.trans (fromRoot b)

private theorem missing_edge {s : N.Switching} {r : N.Reticulation}
    (hn : Function.Injective (fun e => (N.src e, N.tgt e))) (e : {e // N.tgt e = r.1})
    (he : e ≠ s r) : N.underlyingEdge e.1 ∉ (N.switchedUndirected s).edgeSet := by
  intro h
  have hadj := ((N.switchedUndirected s).mem_edgeSet.mp h)
  rw [switchedUndirected, SimpleGraph.fromRel_adj] at hadj
  obtain h | h := hadj.2
  · obtain ⟨f, hs, ht, hchosen⟩ := h
    have hfe : f = e.1 := hn (Prod.ext hs ht)
    have chosen : e.1 = (s r).1 := by
      subst f
      obtain ⟨e, heq⟩ := e
      obtain ⟨v, hv⟩ := r
      dsimp at heq
      subst v
      exact hchosen hv
    exact he (Subtype.ext chosen)
  · exact N.isAcyclic (N.src e.1) <| (Relation.TransGen.single
      (show N.toDigraph.Adj (N.src e.1) (N.tgt e.1) from ⟨e.1, rfl, rfl⟩)).tail
        (N.switchedAdj_le s h)

private theorem cycle_of_missing {s : N.Switching} {r : N.Reticulation}
    (hn : Function.Injective (fun e => (N.src e, N.tgt e))) (e : {e // N.tgt e = r.1})
    (he : e ≠ s r) : ∃ p : N.toGraph.toSimpleGraph.Walk (N.vertex (N.src e.1)) _,
      p.IsCycle ∧ N.underlyingEdge e.1 ∈ p.edges ∧
      ∀ d ∈ p.edges, d = N.underlyingEdge e.1 ∨ d ∈ (N.switchedUndirected s).edgeSet := by
  exact exists_cycle_with_only_missingEdge (N.switchedUndirected_le s)
    (N.undirected_adj (show N.toDigraph.Adj (N.src e.1) (N.tgt e.1) from ⟨e.1, rfl, rfl⟩))
    (fun h => N.missing_edge hn e he ((N.switchedUndirected s).mem_edgeSet.mpr h))
    (N.switchedUndirected_reachable s _ _)

private theorem other_arc (r : N.Reticulation) (e : {e // N.tgt e = r.1}) :
    ∃ f : {e // N.tgt e = r.1}, f ≠ e := ((Nat.card_eq_two_iff' e).mp r.2).exists

private theorem switching_nonempty : Nonempty N.Switching :=
  (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1

private theorem underlyingEdge_injective (hn : Function.Injective (fun e => (N.src e, N.tgt e))) :
    Function.Injective N.underlyingEdge := by
  intro e f h
  rcases (Sym2.eq.trans Sym2.rel_iff).mp h with h | h
  · exact hn (Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2))
  · have h₁ : N.src e = N.tgt f := congrArg Subtype.val h.1
    have h₂ : N.tgt e = N.src f := congrArg Subtype.val h.2
    exact (N.acyclic (N.src e) ((Relation.TransGen.single
      (show N.toDigraph.Adj (N.src e) (N.tgt e) from ⟨e, rfl, rfl⟩)).tail
        ⟨f, h₂.symm, h₁.symm⟩)).elim

/-- In a finite rooted binary level-1 network, two reticulations on the same underlying simple
cycle are the same vertex. To distinguish the cycles of two different reticulations, take one
switching and add back each missing incoming arc separately. Each new cycle omits the other arc.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, the unique reticulation of a cycle. -/
theorem IsLevelOne.eq_reticulation_of_mem_cycle {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne)
    {a} {p : N.toGraph.toSimpleGraph.Walk a a} (hp : p.IsCycle) (r t : N.Reticulation)
    (hr : (⟨r.1, trivial⟩ : N.toGraph.vertexSet) ∈ p.support)
    (ht : (⟨t.1, trivial⟩ : N.toGraph.vertexSet) ∈ p.support) : r = t := by
  obtain ⟨s⟩ := N.switching_nonempty
  obtain ⟨e, he⟩ := N.other_arc r (s r)
  obtain ⟨f, hf⟩ := N.other_arc t (s t)
  obtain ⟨c, hc, hec, hrest⟩ := N.cycle_of_missing hN.1 e he
  obtain ⟨d, hd, hfd, _⟩ := N.cycle_of_missing hN.1 f hf
  have hrc : N.vertex r.1 ∈ c.support :=
    (congrArg (fun v => N.vertex v ∈ c.support) e.2).mp (c.snd_mem_support_of_mem_edges hec)
  have htd : N.vertex t.1 ∈ d.support :=
    (congrArg (fun v => N.vertex v ∈ d.support) f.2).mp (d.snd_mem_support_of_mem_edges hfd)
  have hfp := (hN.2 d p hd hp ⟨_, htd, ht⟩ _).mp hfd
  rcases hrest _ ((hN.2 p c hp hc ⟨_, hr, hrc⟩ _).mp hfp) with eq | h
  · have hfe := N.underlyingEdge_injective hN.1 eq
    exact Subtype.ext (e.2.symm.trans ((congrArg N.tgt hfe.symm).trans f.2))
  · exact (N.missing_edge hN.1 f hf h).elim

private theorem cycle_of_incoming (hN : N.IsLevelOne) {r : N.Reticulation}
    (e : {e // N.tgt e = r.1}) : ∃ p : N.toGraph.toSimpleGraph.Walk (N.vertex (N.src e.1)) _,
      p.IsCycle ∧ N.underlyingEdge e.1 ∈ p.edges := by
  classical
  obtain ⟨s⟩ := N.switching_nonempty
  obtain ⟨f, hf⟩ := N.other_arc r e
  let t := Function.update s r f
  have hne : e ≠ t r := by simpa [t] using hf.symm
  obtain ⟨p, hp, he, _⟩ := N.cycle_of_missing hN.1 e hne
  exact ⟨p, hp, he⟩

private theorem retic_of_cycle_child (hN : N.IsLevelOne) {a}
    {p : N.toGraph.toSimpleGraph.Walk a a} (hp : p.IsCycle) (r t : N.Reticulation)
    (hr : N.vertex r.1 ∈ p.support) (e : {e // N.tgt e = t.1})
    (he : N.vertex (N.src e.1) ∈ p.support) : r = t := by
  obtain ⟨c, hc, hem⟩ := N.cycle_of_incoming hN e
  have he' := (hN.2 c p hc hp ⟨_, c.fst_mem_support_of_mem_edges hem, he⟩ _).mp hem
  exact hN.eq_reticulation_of_mem_cycle hp r t hr (e.2 ▸ p.snd_mem_support_of_mem_edges he')

/-- Every finite rooted binary level-1 network is tree-child. If two children of a tree vertex
were reticulations their incoming arcs would place both on the same cycle through the parent;
a reticulation and its only child cannot both be reticulations for the same reason.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §6, running-time proof of Theorem 6.8. -/
theorem IsLevelOne.isTreeChild {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne) :
    N.IsTreeChild := by
  intro u hu
  by_contra! hbad
  have target (e : E) (he : N.src e = u) : Nat.card {f // N.tgt f = N.tgt e} = 2 := by
    have hh : N.toDigraph.Adj u (N.tgt e) := ⟨e, he, rfl⟩
    have hroot : N.tgt e ≠ N.root := fun eq => N.not_transGen_root u (eq ▸ .single hh)
    have hnot := hbad (N.tgt e) hh
    rcases N.degree_cases (N.tgt e) hroot with h | h | h <;> omega
  have case_two (hc : Nat.card {e // N.src e = u} = 2) : False := by
    obtain ⟨⟨e, he⟩, ⟨f, hf⟩, hef, _⟩ := Nat.card_eq_two_iff.mp hc
    let r : N.Reticulation := ⟨N.tgt e, target e he⟩
    let t : N.Reticulation := ⟨N.tgt f, target f hf⟩
    obtain ⟨p, hp, hep⟩ := N.cycle_of_incoming hN (r := r) ⟨e, rfl⟩
    have hu' := p.fst_mem_support_of_mem_edges hep
    have hrt := N.retic_of_cycle_child hN hp r t (p.snd_mem_support_of_mem_edges hep) ⟨f, rfl⟩
      (show N.vertex (N.src f) ∈ p.support by rwa [hf, ← he])
    exact hef (Subtype.ext (hN.1 (Prod.ext (he.trans hf.symm) (congrArg Subtype.val hrt))))
  by_cases hu0 : u = N.root
  · exact case_two (hu0 ▸ N.outdeg_root)
  rcases N.degree_cases u hu0 with leaf | tree | retic
  · exact hu ((N.mem_range_leaf _).mpr leaf)
  · exact case_two tree.2
  · obtain ⟨_, ⟨⟨e, he⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp retic.2
    let r : N.Reticulation := ⟨N.tgt e, target e he⟩
    obtain ⟨p, hp, hpe⟩ := N.cycle_of_incoming hN (r := r) ⟨e, rfl⟩
    have eq := hN.eq_reticulation_of_mem_cycle hp (⟨u, retic.1⟩ : N.Reticulation) r
      ((congrArg (fun v => N.vertex v ∈ p.support) he).mp (p.fst_mem_support_of_mem_edges hpe))
      (p.snd_mem_support_of_mem_edges hpe)
    exact N.isAcyclic u (.single ⟨e, he, (congrArg Subtype.val eq).symm⟩)


private theorem full_antisymm {a b : V} (h : Relation.ReflTransGen N.toDigraph.Adj a b)
    (h' : Relation.ReflTransGen N.toDigraph.Adj b a) : a = b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with he | hp
  · exact he.symm
  · exact (N.isAcyclic a (hp.trans_left h')).elim

private theorem fixed_arc {a b : V} (h : N.toDigraph.Adj a b)
    (hb : Nat.card {e // N.tgt e = b} ≠ 2) (s : N.Switching) : (N.switchedDigraph s).Adj a b := by
  obtain ⟨e, h₁, h₂⟩ := h
  exact ⟨e, h₁, h₂, fun hr => (hb hr).elim⟩

private theorem different_child (hN : N.IsLevelOne) {a q : V} (haq : N.toDigraph.Adj a q)
    (hna : Nat.card {e // N.tgt e = a} ≠ 2) : ∃ b, N.toDigraph.Adj a b ∧ b ≠ q := by
  obtain ⟨e, he, heq⟩ := haq
  have hc : Nat.card {f // N.src f = a} = 2 := by
    by_cases hr : a = N.root
    · exact hr ▸ N.outdeg_root
    rcases N.degree_cases a hr with h | h | h
    · have hpos := (Nat.card_pos_iff (α := {f // N.src f = a})).mpr ⟨⟨⟨e, he⟩⟩, inferInstance⟩
      omega
    · exact h.2
    · exact (hna h.1).elim
  let e' : {f // N.src f = a} := ⟨e, he⟩
  obtain ⟨f, hne, _⟩ := (Nat.card_eq_two_iff' e').mp hc
  exact ⟨N.tgt f.1, ⟨f, f.2, rfl⟩, fun h => hne (Subtype.ext
    (hN.1 (Prod.ext (f.2.trans he.symm) (h.trans heq.symm))))⟩

private theorem parent_cases {r : N.Reticulation} (s t : N.Switching) (hst : s r ≠ t r)
    {a : V} (ha : N.toDigraph.Adj a r.1) : a = N.src (s r).1 ∨ a = N.src (t r).1 := by
  obtain ⟨f, he, he'⟩ := ha
  let g : {e // N.tgt e = r.1} := ⟨f, he'⟩
  obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (s r)).mp r.2
  by_cases hg : g = s r
  · exact .inl (he.symm.trans (congrArg (fun k => N.src k.1) hg))
  · have eq := (hu g hg).trans (hu _ hst.symm).symm
    exact .inr (he.symm.trans (congrArg (fun k => N.src k.1) eq))

private theorem nonretic_of_mem_cycle (hN : N.IsLevelOne) {a} {c : N.toGraph.toSimpleGraph.Walk a a}
    (hc : c.IsCycle) (r : N.Reticulation) (hr : N.vertex r.1 ∈ c.support) {v : V}
    (hv : N.vertex v ∈ c.support) (hvr : v ≠ r.1) : Nat.card {e // N.tgt e = v} ≠ 2 :=
  fun h => hvr (congrArg Subtype.val (hN.eq_reticulation_of_mem_cycle hc ⟨v, h⟩ r hv hr))

private theorem mem_cycle_parent (hN : N.IsLevelOne) {a} {c : N.toGraph.toSimpleGraph.Walk a a}
    (hc : c.IsCycle) {r : N.Reticulation} (hr : N.vertex r.1 ∈ c.support) (s : N.Switching) :
    N.vertex (N.src (s r).1) ∈ c.support := by
  obtain ⟨d, hd, he⟩ := N.cycle_of_incoming hN (s r)
  have hr' : N.vertex r.1 ∈ d.support :=
    (congrArg (fun v => N.vertex v ∈ d.support) (s r).2).mp (d.snd_mem_support_of_mem_edges he)
  exact c.fst_mem_support_of_mem_edges ((hN.2 d c hd hc ⟨_, hr', hr⟩ _).mp he)

private theorem cycle_prev_mem (hN : N.IsLevelOne) {i} {c : N.toGraph.toSimpleGraph.Walk i i}
    (hc : c.IsCycle) {p a q : V} (hp : N.vertex p ∈ c.support) (hq : N.vertex q ∈ c.support)
    (hpa : Relation.ReflTransGen N.toDigraph.Adj p a) (haq : N.toDigraph.Adj a q) :
    N.vertex a ∈ c.support := by
  by_contra hnot
  have he : s(N.vertex a, N.vertex q) ∉ c.edges := fun h => hnot (c.fst_mem_support_of_mem_edges h)
  have hb : N.toGraph.toSimpleGraph.IsBridge s(N.vertex a, N.vertex q) := by
    rw [Sym2.eq_swap]
    exact hN.isBridge_of_incident_cycle c hc hq (N.undirected_adj haq).symm (Sym2.eq_swap ▸ he)
  obtain ⟨s⟩ := N.switching_nonempty
  have hqp := (N.bridge_reach haq hb s p).mpr (c.reachable_deleteEdge_of_mem_support hq hp he)
  exact N.acyclic q (Relation.TransGen.tail' ((N.ancestor_full hqp).trans hpa) haq)

private theorem not_parent_edge_of_long_cycle (hN : N.IsLevelOne) {a}
    {c : N.toGraph.toSimpleGraph.Walk a a} (hc : c.IsCycle) (hlen : 4 ≤ c.length)
    (r : N.Reticulation) (hr : N.vertex r.1 ∈ c.support) (s t : N.Switching) :
    ¬ N.toDigraph.Adj (N.src (s r).1) (N.src (t r).1) := by
  intro hpq
  have pq := N.undirected_adj hpq
  have pr := N.undirected_adj (N.switchedAdj_le s (N.switched_incoming s r))
  have qr := N.undirected_adj (N.switchedAdj_le t (N.switched_incoming t r))
  let d := Walk.cons pq (.cons qr (.cons pr.symm .nil))
  have hd : d.IsCycle := by
    simp [d, Walk.isCycle_def, Walk.isTrail_def, pq.ne, pq.ne.symm, pr.ne, pr.ne.symm, qr.ne]
  have hr' : N.vertex r.1 ∈ d.support := by simp [d]
  have hs : d.edgeSet = c.edgeSet := Set.ext (hN.2 d c hd hc ⟨_, hr', hr⟩)
  have hl := (hd.isTrail.ncard_edgeSet.symm.trans (congrArg Set.ncard hs)).trans
    hc.isTrail.ncard_edgeSet
  change 3 = c.length at hl
  omega

private theorem siblings_disjoint {s : N.Switching} {a b c : V}
    (hab : (N.switchedDigraph s).Adj a b)
    (hac : (N.switchedDigraph s).Adj a c) (hne : b ≠ c) :
    Disjoint (N.switchedCluster s b) (N.switchedCluster s c) := by
  have no {j k : V} (hj : (N.switchedDigraph s).Adj a j) (hk : (N.switchedDigraph s).Adj a k)
      (hjk : j ≠ k) (h : N.Reach s j k) : False := by
    rcases h.cases_tail with he | ⟨u, hju, hu⟩
    · exact hjk he.symm
    · have hua := N.switched_parent_unique hu hk
      subst u
      exact N.acyclic a ((Relation.TransGen.single (N.switchedAdj_le s hj)).trans_left
        (N.ancestor_full hju))
  exact Set.disjoint_left.mpr fun _ hb hc =>
    (N.switchedAncestors_comparable s hb hc).elim (no hab hac hne) (no hac hab hne.symm)

private theorem crosses_shortcut (hN : N.IsLevelOne) {i} {c : N.toGraph.toSimpleGraph.Walk i i}
    (hc : c.IsCycle) (hlen : 4 ≤ c.length) (r : N.Reticulation) (hr : N.vertex r.1 ∈ c.support)
    (s t : N.Switching) (hst : s r ≠ t r)
    (hreach : Relation.ReflTransGen N.toDigraph.Adj (N.src (s r).1) (N.src (t r).1)) :
    N.CrossesAt s t {v | N.vertex v ∈ c.support} := by
  let p := N.src (s r).1
  let q := N.src (t r).1
  have hpq : p ≠ q := fun he => hst (Subtype.ext
    (hN.1 (Prod.ext he ((s r).2.trans (t r).2.symm))))
  have hpC := N.mem_cycle_parent hN hc hr s
  have hqC := N.mem_cycle_parent hN hc hr t
  obtain he | ⟨a, hpa, haq⟩ := hreach.cases_tail
  · exact (hpq he.symm).elim
  have hap : a ≠ p := fun he => N.not_parent_edge_of_long_cycle hN hc hlen r hr s t
    ((congrArg (fun k => N.toDigraph.Adj k q) he).mp haq)
  have aC := N.cycle_prev_mem hN hc hpC hqC hpa haq
  have hqr := N.switchedAdj_le t (N.switched_incoming t r)
  have hqr' := N.switched_adj_ne (N.switched_incoming t r)
  have har : a ≠ r.1 := by
    intro he
    exact N.acyclic a ((Relation.TransGen.single haq).tail
      ((congrArg (fun k => N.toDigraph.Adj q k) he).mpr hqr))
  have aTree := N.nonretic_of_mem_cycle hN hc r hr aC har
  have qTree := N.nonretic_of_mem_cycle hN hc r hr hqC hqr'
  obtain ⟨b, hab, hbq⟩ := N.different_child hN haq aTree
  have bTree : Nat.card {e // N.tgt e = b} ≠ 2 := by
    intro hbr
    obtain ⟨f, hf, hf'⟩ := hab
    have eq := N.retic_of_cycle_child hN hc r ⟨b, hbr⟩ hr ⟨f, hf'⟩
      ((congrArg (fun v => N.vertex v ∈ c.support) hf).mpr aC)
    have hbr' : b = r.1 := (congrArg Subtype.val eq).symm
    have haqr : a ≠ q := fun h => N.acyclic q (.single
      ((congrArg (fun k => N.toDigraph.Adj k q) h).mp haq))
    exact (N.parent_cases s t hst (show N.toDigraph.Adj a r.1 from ⟨f, hf, hf'.trans hbr'⟩)).elim
      hap haqr
  have av := N.fixed_arc hab bTree
  have aq := N.fixed_arc haq qTree
  obtain ⟨x, hx⟩ := hN.isTreeChild.exists_persistent_leaf b
  obtain ⟨y, hy⟩ := hN.isTreeChild.exists_persistent_leaf q
  obtain ⟨z, hz⟩ := hN.isTreeChild.exists_persistent_leaf r.1
  have hr_not_a : ¬ N.Reach s r.1 a := fun h => N.acyclic r.1 <|
    (Relation.TransGen.tail' (N.ancestor_full h) haq).tail hqr
  have ha_not_r : ¬ N.Reach s a r.1 := by
    intro h
    rcases h.cases_tail with he | ⟨w, haw, hw⟩
    · exact har he.symm
    · have he := N.switched_parent_unique hw (N.switched_incoming s r)
      exact hap (N.full_antisymm
        ((congrArg (fun k => Relation.ReflTransGen N.toDigraph.Adj a k) he).mp
          (N.ancestor_full haw))
        hpa)
  exact ⟨a, aC, q, hqC, x, z, y, (hx s).head (av s),
    Set.disjoint_left.mp (N.siblings_disjoint (av t) (aq t) hbq) (hx t),
    fun h => (N.switchedAncestors_comparable s h (hz s)).elim ha_not_r hr_not_a,
    (hz t).head (N.switched_incoming t r), (hy s).head (aq s), hy t⟩

private theorem crosses_nontrivial (hN : N.IsLevelOne) {i} {c : N.toGraph.toSimpleGraph.Walk i i}
    (hc : c.IsCycle) (hlen : 4 ≤ c.length) (r : N.Reticulation) (hr : N.vertex r.1 ∈ c.support)
    (s t : N.Switching) (hst : s r ≠ t r) : N.CrossesAt s t {v | N.vertex v ∈ c.support} := by
  by_cases hp : Relation.ReflTransGen N.toDigraph.Adj (N.src (s r).1) (N.src (t r).1)
  · exact N.crosses_shortcut hN hc hlen r hr s t hst hp
  by_cases hq : Relation.ReflTransGen N.toDigraph.Adj (N.src (t r).1) (N.src (s r).1)
  · exact N.crosses_swap (N.crosses_shortcut hN hc hlen r hr t s hst.symm hq)
  exact N.crosses_incomparable hN.isTreeChild s t r (N.mem_cycle_parent hN hc hr s)
    (N.mem_cycle_parent hN hc hr t) hp hq

/-- In a finite rooted binary level-1 network, two switchings that choose different incoming arcs
at a non-trivial reticulation (one on a cycle of length at least four) display distinct rooted
trees. No agreement at the other reticulations is required, even when the cycle has a shortcut.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Observation 5.2 and Lemma 5.5. -/
theorem IsLevelOne.displayedClusters_ne_of_nontrivial {N : RootedBinaryNetwork X V E}
    (hN : N.IsLevelOne) (s t : N.Switching) (r : N.Reticulation) (hr : N.IsNontrivialReticulation r)
    (hst : s r ≠ t r) : N.displayedClusters s ≠ N.displayedClusters t := by
  obtain ⟨_, c, hc, hm, hlen⟩ := hr
  exact N.ne_of_crosses (N.crosses_nontrivial hN hc hlen r hm s t hst)

private abbrev bridgeSide (u v : V) : Set V := {w | (N.toGraph.toSimpleGraph.deleteEdges
  {s(N.vertex u, N.vertex v)}).Reachable (N.vertex v) (N.vertex w)}

private theorem crossing_cut (hN : N.IsLevelOne) {s t : N.Switching} {S T : Set V}
    (hS : N.CrossesAt s t S) (hT : N.CrossesAt s t T) {u v : V} (huv : N.toDigraph.Adj u v)
    (hbr : N.toGraph.toSimpleGraph.IsBridge s(N.vertex u, N.vertex v))
    (hIn : S ⊆ N.bridgeSide u v) (hOut : ∀ w ∈ T, w ∉ N.bridgeSide u v) :
    ∃ B ∈ N.displayedClusters s,
      CrossingClustersOn (N.displayedClusters s) (N.displayedClusters t) B ∧
      ∀ b ∈ B, CrossingClustersOn (N.displayedClusters s) (N.displayedClusters t)
        (insert b Bᶜ) := by
  let B : Set X := {x | N.leaf x ∈ N.bridgeSide u v}
  have cone (σ : N.Switching) : N.switchedCluster σ v = B :=
    N.switchedCluster_eq_bridgeSide huv hbr σ
  obtain ⟨a₀, ha₀⟩ := hN.isTreeChild.exists_persistent_leaf v
  have hB : B.Nonempty := ⟨a₀, (cone s) ▸ ha₀ s⟩
  refine ⟨B, ⟨hB, v, cone s⟩, ?_, ?_⟩
  · obtain ⟨p, hp, q, hq, x, y, z, hx, hx', hy, hy', hz, hz'⟩ := hS
    have below (σ : N.Switching) {w : V} (hw : w ∈ S) : N.switchedCluster σ w ⊆ B := by
      intro j hj
      exact (N.bridge_reach huv hbr σ _).mp (((N.bridge_reach huv hbr σ w).mpr (hIn hw)).trans hj)
    exact ⟨_, ⟨⟨x, hx⟩, p, rfl⟩, _, ⟨⟨y, hy'⟩, q, rfl⟩,
      x, below s hp hx, y, below t hq hy', z, below s hp hz, hx, hx', hy, hy', hz, hz'⟩
  · intro b hb
    obtain ⟨p, hp, q, hq, x, y, z, hx, hx', hy, hy', hz, hz'⟩ := hT
    classical
    let rep (j : X) := if j ∈ B then b else j
    have mem (j : X) : rep j ∈ insert b Bᶜ := by by_cases hj : j ∈ B <;> simp [rep, hj]
    have constant (σ : N.Switching) {w : V} (hw : w ∈ T) {i j : X} (hi : i ∈ B) (hj : j ∈ B)
        (hm : i ∈ N.switchedCluster σ w) : j ∈ N.switchedCluster σ w := by
      have hvi : i ∈ N.switchedCluster σ v := (cone σ).symm ▸ hi
      rcases N.switchedAncestors_comparable σ hm hvi with reach | reach
      · exact reach.trans (show j ∈ N.switchedCluster σ v from (cone σ).symm ▸ hj)
      · exact (hOut w hw ((N.bridge_reach huv hbr σ w).mp reach)).elim
    have keep (σ : N.Switching) {w : V} (hw : w ∈ T) (j : X) :
        rep j ∈ N.switchedCluster σ w ↔ j ∈ N.switchedCluster σ w := by
      by_cases hj : j ∈ B
      · simpa [rep, hj] using (Iff.intro (constant σ hw hb hj) (constant σ hw hj hb))
      · simp [rep, hj]
    exact ⟨_, ⟨⟨x, hx⟩, p, rfl⟩, _, ⟨⟨y, hy'⟩, q, rfl⟩,
      rep x, mem x, rep y, mem y, rep z, mem z, (keep s hp x).mpr hx,
      fun h => hx' ((keep t hq x).mp h), fun h => hy ((keep s hp y).mp h),
      (keep t hq y).mpr hy', (keep s hp z).mpr hz, (keep t hq z).mpr hz'⟩

private theorem separate_cycles (hN : N.IsLevelOne) {s t : N.Switching}
    {r j : N.Reticulation} (hrj : r ≠ j) (hr : N.IsNontrivialReticulation r)
    (hj : N.IsNontrivialReticulation j) (ds : s r ≠ t r) (dt : s j ≠ t j) :
    ∃ B ∈ N.displayedClusters s,
      CrossingClustersOn (N.displayedClusters s) (N.displayedClusters t) B ∧
      ∀ b ∈ B, CrossingClustersOn (N.displayedClusters s) (N.displayedClusters t)
        (insert b Bᶜ) := by
  obtain ⟨a, c, hc, hrc, hl⟩ := hr
  obtain ⟨b, d, hd, hjd, hl'⟩ := hj
  have dis : ∀ v ∈ c.support, v ∉ d.support := by
    intro v hv hv'
    have he := hN.2 d c hd hc ⟨v, hv', hv⟩
    obtain ⟨e, hej, hj⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hd.not_nil).mp hjd
    exact hrj (hN.eq_reticulation_of_mem_cycle hc r j hrc
      ((Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mpr ⟨e, (he e).mp hej, hj⟩))
  have cs := N.crosses_nontrivial hN hc hl r hrc s t ds
  have ct := N.crosses_nontrivial hN hd hl' j hjd s t dt
  obtain ⟨x, hx, y, hy, hxy, left, right⟩ := c.exists_exit_between_disjoint_supports d dis
    (N.connected.preconnected a b)
  have hbr := hN.isBridge_of_incident_cycle c hc hx hxy
    (fun he => hy (c.snd_mem_support_of_mem_edges he))
  have hu : N.toDigraph.Adj x.1 y.1 ∨ N.toDigraph.Adj y.1 x.1 := by
    obtain ⟨e, h | h⟩ := hxy.2
    · exact Or.inl ⟨e, h.1, h.2⟩
    · exact Or.inr ⟨e, h.1, h.2⟩
  rcases hu with hu | hu
  · refine N.crossing_cut hN ct cs hu hbr (fun w hw => right _ hw) ?_
    intro w hw hside
    exact (SimpleGraph.isBridge_iff.mp hbr) ((left _ hw).trans hside.symm)
  · have hb' : N.toGraph.toSimpleGraph.IsBridge s(y, x) := Sym2.eq_swap ▸ hbr
    refine N.crossing_cut hN cs ct hu hb' ?_ ?_
    · intro w hw
      change (N.toGraph.toSimpleGraph.deleteEdges {s(y, x)}).Reachable x (N.vertex w)
      rw [Sym2.eq_swap (a := y) (b := x)]; exact left _ hw
    · intro w hw hside
      change (N.toGraph.toSimpleGraph.deleteEdges {s(y, x)}).Reachable x (N.vertex w) at hside
      rw [Sym2.eq_swap (a := y) (b := x)] at hside
      exact (SimpleGraph.isBridge_iff.mp hbr) (hside.trans (right _ hw).symm)

private theorem displayed_laminar (s : N.Switching) : ∀ A ∈ N.displayedClusters s,
    ∀ B ∈ N.displayedClusters s, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  rintro _ ⟨_, u, rfl⟩ _ ⟨_, v, rfl⟩
  by_cases h : Disjoint (N.switchedCluster s u) (N.switchedCluster s v)
  · exact Or.inr (Or.inr h)
  obtain ⟨x, hu, hv⟩ := Set.not_disjoint_iff.mp h
  rcases N.switchedAncestors_comparable s hu hv with h | h
  · exact Or.inr (Or.inl (fun j hj => h.trans hj))
  · exact Or.inl (fun j hj => h.trans hj)

/-- In a finite rooted binary level-1 network, suppose two switchings disagree at two distinct
non-trivial reticulations. Their displayed trees are not related by one rooted subtree prune and
regraft. This includes nested cycles: replacing an entire pendant region by a representative leaf
preserves the conflicting rooted triple on the other side of the separating bridge.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Lemma 5.5, exclusion of nonpartner edges. -/
theorem IsLevelOne.not_adj_of_two_nontrivial {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne)
    (s t : N.Switching) {r j : N.Reticulation} (hrj : r ≠ j) (hr : N.IsNontrivialReticulation r)
    (hj : N.IsNontrivialReticulation j) (ds : s r ≠ t r) (dt : s j ≠ t j) :
    ¬ (clusterSPRGraph (Set.range N.displayedClusters)).Adj
      ⟨_, Set.mem_range_self s⟩ ⟨_, Set.mem_range_self t⟩ := by
  obtain ⟨B, hB, h₁, h₂⟩ := N.separate_cycles hN hrj hr hj ds dt
  exact not_clusterSPRGraph_adj_of_crossings (N.displayed_laminar s)
    (N.displayed_laminar t) hB h₁ h₂

private theorem trivial_switch (hN : N.IsLevelOne) (s t : N.Switching) (r : N.Reticulation)
    (hr : ¬ N.IsNontrivialReticulation r) (hoff : ∀ j, j ≠ r → s j = t j) :
    N.displayedClusters s = N.displayedClusters t := by
  classical
  by_cases same : s r = t r
  · apply congrArg N.displayedClusters
    exact funext fun i => if h : i = r then h ▸ same else hoff i h
  let p := N.src (s r).1
  let q := N.src (t r).1
  have hpq : p ≠ q := fun he => same (Subtype.ext
    (hN.1 (Prod.ext he ((s r).2.trans (t r).2.symm))))
  obtain ⟨c, hc, he⟩ := N.cycle_of_incoming hN (s r)
  have hm : N.vertex r.1 ∈ c.support :=
    (congrArg (fun w => N.vertex w ∈ c.support) (s r).2).mp (c.snd_mem_support_of_mem_edges he)
  have h3 : c.length = 3 := by
    have hle : ¬ 4 ≤ c.length := fun h => hr ⟨_, c, hc, hm, h⟩
    have hlo := hc.three_le_length
    omega
  have hp := N.mem_cycle_parent hN hc hm s
  have hq := N.mem_cycle_parent hN hc hm t
  have ha := c.adj_of_mem_length_three h3 hp hq (fun eq => hpq (congrArg Subtype.val eq))
  have ps := N.switched_incoming s r
  have qt := N.switched_incoming t r
  obtain ⟨_, h | h⟩ := ha.2
  · have hn := N.nonretic_of_mem_cycle hN hc r hm hq (N.switched_adj_ne qt)
    exact N.displayedClusters_eq_of_triangle r hoff (N.fixed_arc ⟨_, h.1, h.2⟩ hn s) ps qt
  · have hn := N.nonretic_of_mem_cycle hN hc r hm hp (N.switched_adj_ne ps)
    exact (N.displayedClusters_eq_of_triangle r (fun j hj => (hoff j hj).symm)
      (N.fixed_arc ⟨_, h.1, h.2⟩ hn t) qt ps).symm

/-- Two switchings of a finite rooted binary level-1 network display the same rooted tree
if and only if they choose the same incoming arc at every non-trivial reticulation. In particular,
any number of choices on triangles may be changed without affecting the displayed tree.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Observation 5.2 and Lemma 5.5. -/
theorem IsLevelOne.displayedClusters_eq_iff {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne)
    (s t : N.Switching) : N.displayedClusters s = N.displayedClusters t ↔
      ∀ r, N.IsNontrivialReticulation r → s r = t r := by
  classical
  refine ⟨fun he r hr => not_ne_iff.mp (fun h =>
    hN.displayedClusters_ne_of_nontrivial s t r hr h he),
    fun ha => ?_⟩
  let _ := Fintype.ofFinite N.Reticulation
  have replace (D : Finset N.Reticulation) (hD : ∀ i ∈ D, ¬ N.IsNontrivialReticulation i)
      (s₁ : N.Switching) (outside : ∀ i ∉ D, s₁ i = t i) :
      N.displayedClusters s₁ = N.displayedClusters t := by
    induction D using Finset.induction_on generalizing s₁ with
    | empty => exact congrArg N.displayedClusters (funext fun i => outside i (by simp))
    | @insert r D _ ih =>
      let m := Function.update s₁ r (t r)
      have first := N.trivial_switch hN s₁ m r (hD _ (Finset.mem_insert_self ..))
        (fun j hj => by simp [m, Function.update_of_ne hj])
      refine first.trans (ih (fun i hi => hD i (Finset.mem_insert_of_mem hi)) m ?_)
      intro i hi
      by_cases hir : i = r
      · subst i; simp [m]
      · simpa [m, Function.update_of_ne hir] using outside i (by simp [hir, hi])
  apply replace (Finset.univ.filter fun i => ¬ N.IsNontrivialReticulation i)
  · exact fun i hi => (Finset.mem_filter.mp hi).2
  · intro i hi
    exact ha i (by simpa using hi)

/-- **Induced hypercube of a level-1 display set.** For a finite rooted binary level-1 network
`N`, let `k` count its non-trivial reticulations, those on underlying cycles with at least four
vertices. Its prune-and-regraft graph on the distinct displayed trees is isomorphic to `Q_k`.
This is a graph isomorphism, not just a spanning cube: adjacency holds in both directions. At
`k = 0` the display set is a singleton and at `k = 1` it consists of the ends of one edge.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Lemma 5.5 (hypercube assertion). -/
theorem IsLevelOne.displayGraph_iso_hypercube {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne) :
    Nonempty (hypercubeGraph (Nat.card {r : N.Reticulation // N.IsNontrivialReticulation r}) ≃g
      clusterSPRGraph (Set.range N.displayedClusters)) := by
  classical
  let I := {r : N.Reticulation // N.IsNontrivialReticulation r}
  let _ := Fintype.ofFinite I
  let idx : I ≃ Fin (Nat.card I) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  let arc (i : I) : Bool ≃ {e // N.tgt e = i.1.1} := by
    let _ := Fintype.ofFinite {e // N.tgt e = i.1.1}
    exact Fintype.equivOfCardEq (by rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, i.1.2])
  obtain ⟨base⟩ := N.switching_nonempty
  let ext (w : Fin (Nat.card I) → Bool) (r : N.Reticulation) : {e // N.tgt e = r.1} :=
    if hr : N.IsNontrivialReticulation r then arc ⟨r, hr⟩ (w (idx ⟨r, hr⟩)) else base r
  let f (w : Fin (Nat.card I) → Bool) := Set.rangeFactorization N.displayedClusters (ext w)
  have get (w : Fin (Nat.card I) → Bool) (i : I) : ext w i.1 = arc i (w (idx i)) := by
    obtain ⟨r, hr⟩ := i
    simp [ext, hr]
  have eqbit (x y : Fin (Nat.card I) → Bool) (i : I) :
      ext x i.1 = ext y i.1 ↔ x (idx i) = y (idx i) := by rw [get, get, Equiv.apply_eq_iff_eq]
  have inj : Function.Injective f := by
    intro x y h
    have ha := (hN.displayedClusters_eq_iff (ext x) (ext y)).mp (congrArg Subtype.val h)
    funext j
    obtain ⟨i, rfl⟩ := idx.surjective j
    exact (eqbit x y i).mp (ha i.1 i.2)
  have surj : Function.Surjective f := by
    rintro ⟨_, s, rfl⟩
    let w (j : Fin (Nat.card I)) := (arc (idx.symm j)).symm (s (idx.symm j).1)
    refine ⟨w, Subtype.ext ((hN.displayedClusters_eq_iff _ _).mpr ?_)⟩
    intro r hr
    let i : I := ⟨r, hr⟩
    change ext w i.1 = s i.1
    have hw : w (idx i) = (arc i).symm (s i.1) :=
      congrArg (fun j : I => (arc j).symm (s j.1)) (idx.symm_apply_apply i)
    rw [get, hw, Equiv.apply_symm_apply]
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨inj, surj⟩, map_rel_iff' := ?_ }⟩
  intro x y
  rw [hypercubeGraph_adj]
  constructor
  · intro he
    have hne : x ≠ y := fun h => he.ne (congrArg f h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨j, hj, fun l hl => ?_⟩
    by_contra hlj
    let a := idx.symm l
    let b := idx.symm j
    have ds : ext x a.1 ≠ ext y a.1 := fun h => hl (by simpa [a] using (eqbit x y a).mp h)
    have dt : ext x b.1 ≠ ext y b.1 := fun h => hj (by simpa [b] using (eqbit x y b).mp h)
    exact hN.not_adj_of_two_nontrivial _ _ (fun h => hlj (idx.symm.injective (Subtype.ext h)))
      a.2 b.2 ds dt he
  · rintro ⟨j, hj, huniq⟩
    let r := idx.symm j
    apply N.displayedClusters_adj_of_switch r.1
    · intro i hi
      by_cases hnon : N.IsNontrivialReticulation i
      · let i' : I := ⟨i, hnon⟩
        apply (eqbit x y i').mpr
        exact not_ne_iff.mp (fun h => hi (congrArg Subtype.val
          (idx.eq_symm_apply.mpr (huniq _ h) : i' = r)))
      · simp [ext, hnon]
    · exact fun h => hj (congrFun (inj (Subtype.ext h)) j)

open Classical in
/-- The prune-and-regraft graph of the distinct displayed trees of a finite rooted binary level-1
network has a Hamilton cycle whenever it has at least two non-trivial reticulations, irrespective
of the number of triangle reticulations. The cycle visits every displayed tree exactly once.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Corollary 5.3. -/
theorem IsLevelOne.exists_displayHamiltonCycle {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne)
    (hk : 2 ≤ Nat.card {r : N.Reticulation // N.IsNontrivialReticulation r}) :
    ∃ a, ∃ p : (clusterSPRGraph (Set.range N.displayedClusters)).Walk a a,
      p.IsHamiltonianCycle := by
  obtain ⟨e⟩ := hN.displayGraph_iso_hypercube
  let k := Nat.card {r : N.Reticulation // N.IsNontrivialReticulation r}
  have hsize : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨a, p, hp⟩ := hypercubeGraph_isHamiltonian hk (by simpa using (by omega : 2 ^ k ≠ 1))
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

/-- Fix a label `x` in an arbitrary type `X`. The cluster rSPR graph with exactly one vertex,
namely the cluster family whose sole member is `{x}`, is isomorphic to the zero-dimensional
hypercube. The vertex set is prescribed; no network or display operation is assumed here.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 (the rSPR graph and `Q₀`);
the singleton-graph calculation is derived here. -/
theorem oneVertexDisplay_iso_hypercube_zero {X : Type*} (x : X) :
    Nonempty (hypercubeGraph 0 ≃g clusterSPRGraph ({{{x}}} : Set (Set (Set X)))) := by
  let H : Set (Set X) := {{x}}
  let P : Set (Set (Set X)) := {H}
  let e : (Fin 0 → Bool) ≃ P := ⟨fun _ => ⟨H, rfl⟩, fun _ => Fin.elim0,
    fun _ => Subsingleton.elim _ _, fun p => Subtype.ext (Set.mem_singleton_iff.mp p.2).symm⟩
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  rw [Subsingleton.elim a b]
  simp

open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted in
/-- **Ambient rSPR distance for two changed non-trivial reticulations.** Let `N` be a finite
rooted binary level-1 network on a finite, nonempty taxon type. Suppose switchings `s,t` choose
different incoming arcs at two distinct reticulations on cycles of length at least four. Let
`A,B` be any rooted binary tree representatives of the two displays, with the artificial root
label `none` and the original taxa embedded by `some`. Their ordinary, unrestricted rSPR distance
is at least two. In particular, forbidding a shortcut does not depend on keeping intermediate
trees inside the display set.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Lemma 5.5 (nonpartner edges), with the
rooted distance of §2. -/
theorem IsLevelOne.two_le_rsprDist_of_two_nontrivial {X : Type} [Fintype X] [DecidableEq X]
    [Nonempty X] {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne) (s t : N.Switching)
    {r j : N.Reticulation} (hrj : r ≠ j) (hr : N.IsNontrivialReticulation r)
    (hj : N.IsNontrivialReticulation j) (ds : s r ≠ t r) (dt : s j ≠ t j)
    (A B : UnrootedBinaryTree (Option X))
    (hA : rootedClusterFamily none A = rootAugmentedClusters (N.displayedClusters s))
    (hB : rootedClusterFamily none B = rootAugmentedClusters (N.displayedClusters t)) :
    2 ≤ rsprDist none A B := by
  classical
  let P := Set.range N.displayedClusters
  let v : P := ⟨_, Set.mem_range_self s⟩
  let w : P := ⟨_, Set.mem_range_self t⟩
  have hvw : v ≠ w := fun he => hN.displayedClusters_ne_of_nontrivial s t r hr ds
    (congrArg Subtype.val he)
  have existsRep (p : P) : ∃ T : UnrootedBinaryTree (Option X),
      rootedClusterFamily none T = rootAugmentedClusters p.1 := by
    obtain ⟨H, σ, rfl⟩ := p
    exact exists_rootAugmentedTree _ (N.isBinaryHierarchy_displayedClusters σ)
  let rep (p : P) := if p = v then A else if p = w then B else (existsRep p).choose
  have correct (p : P) : rootedClusterFamily none (rep p) = rootAugmentedClusters p.1 := by
    by_cases pv : p = v
    · subst p; simpa [rep, v] using hA
    by_cases pw : p = w
    · subst p; simpa [rep, pv, w] using hB
    · simpa [rep, pv, pw] using (existsRep p).choose_spec
  obtain ⟨e⟩ := hN.displayGraph_iso_hypercube
  have conn := e.connected_iff.mp (hypercubeGraph_connected _)
  obtain ⟨walk⟩ := conn.preconnected v w
  obtain ⟨C, hC, h₁, h₂⟩ := N.separate_cycles hN hrj hr hj ds dt
  have ha : rep v = A := by simp [rep]
  have hb : rep w = B := by simp [rep, hvw.symm]
  simpa only [ha, hb] using
    two_le_augmented_rsprDist_of_crossings rep correct walk hC h₁ h₂

open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted in
/-- For a finite rooted binary level-1 network on a finite nonempty taxon type, the ordinary
rSPR distance between rooted binary representatives of two displayed trees is one **if and only
if** the two switchings differ at exactly one non-trivial reticulation. Choices on triangles
may differ arbitrarily. The artificial root is `none`, with every ordinary taxon labelled by
`some`; representatives are otherwise arbitrary.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Lemma 5.5 (the cube adjacency relation). -/
theorem IsLevelOne.rsprDist_eq_one_iff {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {N : RootedBinaryNetwork X V E} (hN : N.IsLevelOne) (s t : N.Switching)
    (A B : UnrootedBinaryTree (Option X))
    (hA : rootedClusterFamily none A = rootAugmentedClusters (N.displayedClusters s))
    (hB : rootedClusterFamily none B = rootAugmentedClusters (N.displayedClusters t)) :
    rsprDist none A B = 1 ↔ ∃! i : {r : N.Reticulation // N.IsNontrivialReticulation r},
      s i.1 ≠ t i.1 := by
  classical
  constructor
  · intro hd
    by_cases noneDiff : ∀ i, N.IsNontrivialReticulation i → s i = t i
    · have he := (hN.displayedClusters_eq_iff s t).mpr noneDiff
      have h0 := rsprDist_zero_of_rootedClusterFamily_eq (hA.trans
        ((congrArg rootAugmentedClusters he).trans hB.symm))
      omega
    push Not at noneDiff
    obtain ⟨r, hr, hne⟩ := noneDiff
    refine ⟨⟨r, hr⟩, hne, fun i hi => ?_⟩
    apply Subtype.ext
    by_contra hneq
    have hh := hN.two_le_rsprDist_of_two_nontrivial s t hneq i.2 hr hi hne A B hA hB
    omega
  · rintro ⟨i, hi, huniq⟩
    let m := Function.update s i.1 (t i.1)
    have hm : N.displayedClusters m = N.displayedClusters t := by
      apply (hN.displayedClusters_eq_iff m t).mpr
      intro r hr
      by_cases he : r = i.1
      · subst r; simp [m]
      · simp only [m, Function.update_of_ne he]
        exact not_ne_iff.mp (fun h => he (congrArg Subtype.val (huniq ⟨r, hr⟩ h)))
    have ds : s i.1 ≠ m i.1 := by simpa [m] using hi
    have adj := N.displayedClusters_adj_of_switch (s := s) (t := m) i.1
      (fun j hj => by simp [m, Function.update_of_ne hj])
      (hN.displayedClusters_ne_of_nontrivial s m i.1 i.2 ds)
    let P := Set.range N.displayedClusters
    have hv : (⟨_, Set.mem_range_self m⟩ : P) = ⟨_, Set.mem_range_self t⟩ := Subtype.ext hm
    rw [hv] at adj
    exact rsprDist_eq_one_of_adj_augmented hA hB adj

end Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork
