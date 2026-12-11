/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Roots and connected induced subgraphs of directed graphs

In a finite DAG, a unique source reaches every vertex. In a rooted tree, a nonempty
vertex set is closed under taking parents exactly when it contains the root and is connected
after forgetting edge directions. Both statements concern paths *inside* the indicated graph.
-/

@[expose] public section

namespace Digraph

open Relation

variable {V : Type*}

/-- For a digraph `G` and a set `s` of vertices, the induced digraph has vertex type `s`
    and an edge `x → y` exactly when their underlying vertices have that edge in `G`.

Sources: López Sánchez and Lafond, *Predicting horizontal gene transfers with perfect transfer
networks* (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
def vertexInduced (G : Digraph V) (s : Set V) : Digraph s where
  Adj x y := G.Adj x.val y.val

/-- If `G` has no directed cycle, neither does the digraph induced on any vertex set `s`.

Sources: López Sánchez and Lafond (2024), proof of Theorem 2, doi:10.1186/s13015-023-00242-2. -/
theorem IsAcyclic.vertexInduced {G : Digraph V} (hG : G.IsAcyclic) (s : Set V) :
    (G.vertexInduced s).IsAcyclic := fun v h ↦
  hG v.val (h.lift Subtype.val (fun _ _ hxy ↦ hxy))

private theorem weakReach_of_directed {G : Digraph V} {a b : V}
    (h : ReflTransGen G.Adj a b) : (SimpleGraph.fromRel G.Adj).Reachable a b := by
  induction h with
  | refl => exact .rfl
  | @tail x y _ hxy ih =>
    by_cases heq : x = y
    · exact heq ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable (G := SimpleGraph.fromRel G.Adj)
        ⟨heq, Or.inl hxy⟩)

/-- In a finite acyclic digraph, there is exactly one vertex reaching every vertex by a directed
path (including the length-zero path) if and only if the underlying undirected graph is connected
and exactly one vertex has no incoming edge. On the empty graph both sides are false.

Sources: López Sánchez and Lafond (2024), graph argument in the proof of Theorem 2,
doi:10.1186/s13015-023-00242-2; stated here for arbitrary finite DAGs. -/
theorem IsAcyclic.existsUnique_reachesAll_iff [Finite V] {G : Digraph V} (hG : G.IsAcyclic) :
    (∃! a, ∀ v, ReflTransGen G.Adj a v) ↔
      (SimpleGraph.fromRel G.Adj).Connected ∧ ∃! a, ∀ u, ¬ G.Adj u a := by
  have source {a : V} (ha : ∀ v, ReflTransGen G.Adj a v) (u : V) (hua : G.Adj u a) :
      False := hG a (TransGen.tail' (ha u) hua)
  constructor
  · rintro ⟨a, ha, -⟩
    refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).2
      ⟨a, fun v ↦ weakReach_of_directed (ha v)⟩, a, source ha, ?_⟩
    intro b hb
    rcases (ha b).cases_tail with h | ⟨u, -, hub⟩
    · exact h
    · exact (hb u hub).elim
  · rintro ⟨-, a, _, huniq⟩
    refine ⟨a, ?_, fun b hb ↦ huniq b (source hb)⟩
    intro v
    induction v using (isAcyclic_iff_wellFounded.1 hG).induction with
    | h v ih =>
      by_cases hv : ∃ u, G.Adj u v
      · obtain ⟨u, huv⟩ := hv
        exact (ih u huv).tail huv
      · exact (huniq v (fun u huv ↦ hv ⟨u, huv⟩)) ▸ ReflTransGen.refl

private theorem restrict_to_parentClosed {T : Digraph V} {s : Set V}
    (hs : ∀ u v, T.Adj u v → v ∈ s → u ∈ s) {u v : V} (p : ReflTransGen T.Adj u v) :
    ∀ hv : v ∈ s, ∃ hu : u ∈ s,
      ReflTransGen (T.vertexInduced s).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | refl => exact fun hv ↦ ⟨hv, .refl⟩
  | tail _ e ih =>
    intro hv
    obtain ⟨hu, q⟩ := ih (hs _ _ e hv)
    exact ⟨hu, q.tail e⟩

private theorem path_to_parent {T : Digraph V} {r : V} (hT : T.IsRootedTree r)
    {s : Set V} {hr : r ∈ s} {v : s} {u : V}
    (p : ReflTransGen (T.vertexInduced s).Adj ⟨r, hr⟩ v) (huv : T.Adj u v.val) :
    ∃ hu : u ∈ s, ReflTransGen (T.vertexInduced s).Adj ⟨r, hr⟩ ⟨u, hu⟩ := by
  have hv : v.val ≠ r := fun h ↦ hT.2.1 u (h ▸ huv)
  rcases p.cases_tail with h | ⟨q, hq, hqv⟩
  · exact (hv (congrArg Subtype.val h)).elim
  · have huq : u = q.val := (hT.2.2.1 v.val hv).unique huv hqv
    subst u
    exact ⟨q.property, hq⟩

/-- In a directed tree rooted at `r`, a set `s` is closed under taking parents if and only if
it is empty or it contains `r` and its induced undirected graph is connected. This also holds
for an infinite tree when every vertex is reached from the root by a finite directed path.

Sources: López Sánchez and Lafond (2024), proof of Theorem 2, doi:10.1186/s13015-023-00242-2;
the rooted-tree assertion is derived here without finiteness. -/
theorem IsRootedTree.parentClosed_iff {T : Digraph V} {r : V} (hT : T.IsRootedTree r)
    (s : Set V) : (∀ u v, T.Adj u v → v ∈ s → u ∈ s) ↔
      s = ∅ ∨ r ∈ s ∧ (SimpleGraph.fromRel (T.vertexInduced s).Adj).Connected := by
  constructor
  · intro hs
    rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact Or.inl he
    · obtain ⟨hr, -⟩ := restrict_to_parentClosed hs (hT.2.2.2 x) hx
      refine Or.inr ⟨hr, (SimpleGraph.connected_iff_exists_forall_reachable _).2
        ⟨⟨r, hr⟩, fun v ↦ ?_⟩⟩
      obtain ⟨_, q⟩ := restrict_to_parentClosed hs (hT.2.2.2 v.val) v.property
      exact weakReach_of_directed q
  · rintro (rfl | ⟨hr, hc⟩) u v huv hv
    · exact hv.elim
    · have inside (x : s) : ReflTransGen (T.vertexInduced s).Adj ⟨r, hr⟩ x := by
        have p := (SimpleGraph.reachable_iff_reflTransGen ..).1
          (hc.preconnected (⟨r, hr⟩ : s) x)
        induction p with
        | refl => exact .refl
        | tail _ he ih =>
          rcases he.2 with e | e
          · exact ih.tail e
          · obtain ⟨_, q⟩ := path_to_parent hT ih e
            exact q
      exact (path_to_parent hT (inside ⟨v, hv⟩) huv).choose

end Digraph
