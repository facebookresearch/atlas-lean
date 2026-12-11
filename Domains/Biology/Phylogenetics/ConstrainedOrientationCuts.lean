/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.IndegreeOrientation
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Constrained orientation of undirected phylogenetic networks

The root is a new vertex on a designated edge. In the binary specialization, the prescribed
reticulations each require two incoming arcs. A cut then has one deleted edge at each marked
reticulation, not just the same number of marked vertices and deleted edges.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics

open SimpleGraph Finset
open scoped Classical

variable {V X : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A finite connected simple phylogenetic network `G` with a distinguished edge from `a` to
`b` (unordered). No vertex has degree two; its degree-one vertices are bijectively labelled by
the nonempty taxon type `X`.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, §§2–3. -/
structure RootEdgeNetwork (X : Type*) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  /-- One endpoint of the edge receiving the root. -/
  a : V
  /-- The other endpoint. -/
  b : V
  /-- The chosen endpoints are adjacent. -/
  rootEdge : G.Adj a b
  /-- The underlying graph is connected. -/
  connected : G.Preconnected
  /-- There are no degree-two vertices before subdivision. -/
  noTwo : ∀ v, G.degree v ≠ 2
  /-- The taxa label precisely the leaves, without repetition. -/
  labels : X ≃ {v // G.degree v = 1}
  /-- The taxon set is nonempty. -/
  taxaNonempty : Nonempty X

namespace RootEdgeNetwork

/-- Delete the designated edge of a finite edge-rooted phylogenetic network, embed the original
vertices by `some`, and connect a fresh vertex `none` to both endpoints of the deleted edge.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Def. 1. -/
def subdivision (N : RootEdgeNetwork X G) : SimpleGraph (Option V) :=
  (G.deleteEdges {s(N.a, N.b)}).map Function.Embedding.some ⊔ edge none (some N.a) ⊔
    edge none (some N.b)

/-- In a finite phylogenetic network subdivided at the distinguished edge, the fresh root is
adjacent to precisely the two original endpoints.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Def. 1. -/
theorem root_adj (N : RootEdgeNetwork X G) (v : V) :
    N.subdivision.Adj none (some v) ↔ v = N.a ∨ v = N.b := by
  simp [subdivision, sup_adj, map_adj', edge_adj]

/-- In a finite phylogenetic network subdivided at a distinguished edge, two original vertices
remain adjacent exactly when they were adjacent and their pair was not the distinguished edge.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Def. 1. -/
theorem old_adj (N : RootEdgeNetwork X G) (u v : V) :
    N.subdivision.Adj (some u) (some v) ↔ G.Adj u v ∧ s(u,v) ≠ s(N.a,N.b) := by
  by_cases e : u = v
  · subst v; simp
  · simp [subdivision, sup_adj, map_adj', edge_adj, e]

/-- Adjacency in the root subdivision of a finite phylogenetic network is decidable when vertex
equality and adjacency in the original graph are decidable.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Def. 1. -/
instance (N : RootEdgeNetwork X G) [DecidableEq V] : DecidableRel N.subdivision.Adj := by
  intro u v
  cases u <;> cases v
  · exact isFalse (N.subdivision.loopless.irrefl _)
  · exact decidable_of_iff' _ (root_adj N _)
  · exact decidable_of_iff' _ ((N.subdivision.adj_comm _ _).trans (root_adj N _))
  · exact decidable_of_iff' _ (old_adj N _ _)

private theorem subdiv_preconnected (N : RootEdgeNetwork X G) : N.subdivision.Preconnected := by
  have ra := ((root_adj N N.a).2 (Or.inl rfl)).reachable
  have rb := ((root_adj N N.b).2 (Or.inr rfl)).reachable
  have lift {u v : V} (h : G.Adj u v) : N.subdivision.Reachable (some u) (some v) := by
    by_cases e : s(u,v) = s(N.a,N.b)
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ra.symm.trans rb
      · exact rb.symm.trans ra
    · exact ((old_adj N u v).2 ⟨h, e⟩).reachable
  have reach (v : V) : N.subdivision.Reachable none (some v) := by
    have path := (G.reachable_iff_reflTransGen N.a v).mp (N.connected N.a v)
    induction path with
    | refl => exact ra
    | tail _ h ih => exact ih.trans (lift h)
  have all (w : Option V) : N.subdivision.Reachable none w := by
    cases w with
    | none => exact .rfl
    | some v => exact reach v
  exact fun u v => (all u).symm.trans (all v)

private theorem subdiv_degree_root (N : RootEdgeNetwork X G) [DecidableEq V] :
    N.subdivision.degree none = 2 := by
  have eqn : N.subdivision.neighborFinset none = {some N.a, some N.b} := by
    ext w
    cases w <;> simp [mem_neighborFinset, root_adj]
  rw [← card_neighborFinset_eq_degree, eqn]
  simp [N.rootEdge.ne]

private theorem subdiv_degree_some (N : RootEdgeNetwork X G) [DecidableEq V] (v : V) :
    N.subdivision.degree (some v) = G.degree v := by
  classical
  by_cases hv : v = N.a ∨ v = N.b
  · let w := if v = N.a then N.b else N.a
    have hw : w ∈ G.neighborFinset v := by
      rcases hv with h | h
      · subst v; simpa [w] using N.rootEdge
      · subst v; simpa [w, N.rootEdge.ne.symm] using N.rootEdge.symm
    have eqn : N.subdivision.neighborFinset (some v) =
        insert none (((G.neighborFinset v).erase w).map Function.Embedding.some) := by
      ext x
      cases x with
      | none => simpa [mem_neighborFinset, N.subdivision.adj_comm (some v) none, root_adj] using hv
      | some x =>
        simp only [mem_neighborFinset, old_adj, mem_insert, reduceCtorEq, false_or, mem_map,
          Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, mem_erase]
        simp only [ne_eq, Sym2.eq_iff]
        rcases hv with h | h <;> subst v <;> simp [w, N.rootEdge.ne, N.rootEdge.ne.symm, and_comm]
    rw [← card_neighborFinset_eq_degree, eqn, card_insert_of_notMem (by simp), card_map]
    exact card_erase_add_one hw
  · have eqn : N.subdivision.neighborFinset (some v) =
        (G.neighborFinset v).map Function.Embedding.some := by
      ext x
      cases x with
      | none => simp [mem_neighborFinset, N.subdivision.adj_comm (some v) none, root_adj, hv]
      | some x => simp [mem_neighborFinset, old_adj, ne_eq, not_or.mp hv |>.1,
                      not_or.mp hv |>.2]
    rw [← card_neighborFinset_eq_degree, eqn, card_map, card_neighborFinset_eq_degree]

private theorem subdiv_card (N : RootEdgeNetwork X G) [DecidableEq V] :
    N.subdivision.edgeFinset.card = G.edgeFinset.card + 1 := by
  have hs := N.subdivision.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, subdiv_degree_root] at hs
  simp only [subdiv_degree_some] at hs
  have hg := G.sum_degrees_eq_twice_card_edges
  omega

/-- A directed relation on the subdivision of a finite edge-rooted phylogenetic network is a
constrained orientation for `d` when it is acyclic, directs every edge exactly once, gives the
fresh root indegree zero and outdegree two and each original vertex indegree `d v > 0`, and
has the original leaves as its only sinks, each of indegree one. No original vertex has both
indegree and outdegree one.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, §§2–3. -/
def IsConstrainedOrientation (N : RootEdgeNetwork X G) (d : V → ℕ)
    (D : Option V → Option V → Prop) : Prop :=
  N.subdivision.IsIndegreeOrientation (Option.elim' 0 d) D ∧
    (univ.bipartiteBelow (fun u v => D v u) none).card = 2 ∧
    ∀ v, 0 < d v ∧ ((univ.bipartiteBelow (fun u w => D w u) (some v)).card = 0 ↔ G.degree v = 1) ∧
      (G.degree v = 1 → d v = 1) ∧
      ¬(d v = 1 ∧ (univ.bipartiteBelow (fun u w => D w u) (some v)).card = 1)

private theorem constrained_of_legal (N : RootEdgeNetwork X G) {d : V → ℕ}
    (legal : ∀ v, if G.degree v = 1 then d v = 1 else 0 < d v ∧ d v < G.degree v)
    {D : Option V → Option V → Prop}
    (h : N.subdivision.IsIndegreeOrientation (Option.elim' 0 d) D) :
    N.IsConstrainedOrientation d D := by
  classical
  refine ⟨h, ?_, ?_⟩
  · have hd := h.1.degree_eq_in_add_out none
    rw [subdiv_degree_root, h.2.2] at hd
    simpa using hd.symm
  · intro v
    have hd := h.1.degree_eq_in_add_out (some v)
    rw [subdiv_degree_some, h.2.2] at hd
    change G.degree v = d v + _ at hd
    have hv := legal v
    have h2 := N.noTwo v
    split at hv <;> omega

/-- For a finite connected simple phylogenetic network with a fixed root edge, prescribe
indegree one at each leaf and a positive indegree strictly less than the degree at every other
vertex. There is a unique rooted acyclic phylogenetic orientation exactly when there is no
degree cut after subdividing that edge and the sum of original indegrees is `|E| + 1`.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4,
Definition 1 and Theorems 1–2. -/
theorem existsUnique_constrainedOrientation_iff (N : RootEdgeNetwork X G) (d : V → ℕ)
    (legal : ∀ v, if G.degree v = 1 then d v = 1 else 0 < d v ∧ d v < G.degree v) :
    (∃! D, N.IsConstrainedOrientation d D) ↔
      (¬∃ M C, N.subdivision.IsDegreeCut none (Option.elim' 0 d) M C) ∧
      ∑ v, d v = G.edgeFinset.card + 1 := by
  classical
  have pos (v : Option V) (hv : v ≠ none) : 0 < Option.elim' 0 d v := by
    obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp hv
    have hh := legal w
    change 0 < d w
    split at hh <;> omega
  have h := existsUnique_indegreeOrientation_iff N.subdiv_preconnected none
    (Option.elim' 0 d) rfl pos
  rw [Fintype.sum_option, subdiv_card] at h
  simp only [Option.elim', zero_add] at h
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨D, hd, _⟩
    exact ⟨D, hd.1, fun _ k => k.unique hd.1⟩
  · rintro ⟨D, hd, huniq⟩
    exact ⟨D, constrained_of_legal N legal hd, fun _ k => huniq _ k.1⟩

/-- In the subdivision of a finite phylogenetic network with prescribed reticulation set `R`,
a reticulation cut separates nonempty marked vertices `M ⊆ some(R)` from the root. Every cut
edge meets exactly one mark and each mark meets exactly one cut edge.
Sources:
- Huber et al., *Rooting for phylogenetic networks*, arXiv:1906.07430v1, Definition 2
  (per-reticulation incidence).
- Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Definition 1
  specialized to binary demands. -/
def IsReticulationCut (N : RootEdgeNetwork X G) (R : Finset V) (M : Finset (Option V))
    (C : SimpleGraph (Option V)) : Prop :=
  N.subdivision.IsMarkedEdgeCut none M C ∧ M ⊆ R.map Function.Embedding.some ∧
    ∀ v ∈ M, (univ.bipartiteBelow C.Adj v).card = 1

/-- In any reticulation cut of an edge-rooted finite phylogenetic network, the number of marks
equals the number of deleted edges, since each mark meets one edge and each edge meets one mark.
Sources:
- Huber et al., *Rooting for phylogenetic networks*, arXiv:1906.07430v1, Definition 2.
- Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4,
  Definitions 1–2. -/
theorem IsReticulationCut.card_eq {N : RootEdgeNetwork X G} {R : Finset V}
    {M : Finset (Option V)} {C : SimpleGraph (Option V)} (h : N.IsReticulationCut R M C) :
    M.card = C.edgeSet.ncard := by
  rw [← h.1.sum_cut_degrees]
  exact (Finset.sum_congr rfl (fun v hv => h.2.2 v hv) |>.trans (by simp)).symm

private theorem binary_cut_iff (N : RootEdgeNetwork X G) [DecidableEq V] (R : Finset V)
    (M : Finset (Option V)) (C : SimpleGraph (Option V)) :
    N.subdivision.IsDegreeCut none (Option.elim' 0 fun v => if v ∈ R then 2 else 1) M C ↔
      N.IsReticulationCut R M C := by
  constructor
  · rintro ⟨h, deg⟩
    refine ⟨h, ?_, ?_⟩
    · intro v hv
      obtain ⟨lo, hi⟩ := deg v hv
      cases v with
      | none => exact False.elim ((Nat.not_lt_zero _) hi)
      | some v =>
        by_cases mem : v ∈ R
        · exact mem_map.mpr ⟨v, mem, rfl⟩
        · simp only [Option.elim', ite_eq_right mem] at hi
          omega
    · intro v hv
      obtain ⟨lo, hi⟩ := deg v hv
      cases v with
      | none => exact False.elim ((Nat.not_lt_zero _) hi)
      | some v => simp only [Option.elim'] at hi; split at hi <;> omega
  · rintro ⟨h, sub, one⟩
    refine ⟨h, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_map.mp (sub hv)
    change 0 < (univ.bipartiteBelow C.Adj (some w)).card ∧
      (univ.bipartiteBelow C.Adj (some w)).card < (if w ∈ R then 2 else 1)
    rw [one (some w) hv, ite_eq_left hw]
    decide

/-- In a finite binary phylogenetic network with a specified root edge, let `R` be any set of
prescribed reticulations. The unique acyclic orientation giving indegree two on `R` and one
elsewhere exists exactly when there is no reticulation cut (one cut edge at each mark) and
`|R| = |E| + 1 − |V|`. The latter ordering of natural subtraction includes trees correctly.
Sources:
- Huber et al., *Rooting for phylogenetic networks*, arXiv:1906.07430v1, Definition 2.
- Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Theorem 3 with
  the per-reticulation incidence condition of Definition 1 specialized to binary demands. -/
theorem existsUnique_binaryOrientation_iff (N : RootEdgeNetwork X G) [DecidableEq V]
    (binary : ∀ v, G.degree v = 1 ∨ G.degree v = 3) (R : Finset V) :
    (∃! D, N.IsConstrainedOrientation (fun v => if v ∈ R then 2 else 1) D) ↔
      (¬∃ M C, N.IsReticulationCut R M C) ∧ R.card = G.edgeFinset.card + 1 - Fintype.card V := by
  classical
  let d (v : V) := if v ∈ R then 2 else 1
  have pos (v : Option V) (hv : v ≠ none) : 0 < Option.elim' 0 d v := by
    cases v with
    | none => exact False.elim (hv rfl)
    | some v => change 0 < (if v ∈ R then 2 else 1); split <;> decide
  have hgeneric := existsUnique_indegreeOrientation_iff N.subdiv_preconnected none
    (Option.elim' 0 d) rfl pos
  have sums : ∑ v, d v = Fintype.card V + R.card := by
    have term (v : V) : d v = 1 + if v ∈ R then 1 else 0 := by by_cases hv : v ∈ R <;> simp [d, hv]
    simp [term, sum_add_distrib]
  have sz : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    let : Nonempty V := ⟨N.a⟩
    have con : G.Connected := ⟨N.connected⟩
    simpa [Nat.card_eq_fintype_card, G.card_edgeSet] using con.card_vert_le_card_edgeSet_add_one
  rw [Fintype.sum_option, subdiv_card] at hgeneric
  simp only [Option.elim', zero_add, sums] at hgeneric
  have cut : (∃ M C, N.subdivision.IsDegreeCut none (Option.elim' 0 d) M C) ↔
      ∃ M C, N.IsReticulationCut R M C :=
    exists_congr fun M => exists_congr fun C => binary_cut_iff N R M C
  rw [cut] at hgeneric
  constructor
  · rintro ⟨D, hd, _⟩
    have hh := hgeneric.mp ⟨D, hd.1, fun _ k => k.unique hd.1⟩
    exact ⟨hh.1, by omega⟩
  · rintro ⟨no, count⟩
    obtain ⟨D, hd, uniq⟩ := hgeneric.mpr ⟨no, by omega⟩
    have legal (v : V) : if G.degree v = 1 then d v = 1 else 0 < d v ∧ d v < G.degree v := by
      have deg := hd.1.degree_eq_in_add_out (some v)
      rw [subdiv_degree_some, hd.2.2] at deg
      change G.degree v = d v + _ at deg
      rcases binary v with h | h
      · rw [ite_eq_left h]
        have hpos := pos (some v) (by simp)
        change 0 < d v at hpos
        omega
      · rw [ite_eq_right (by omega)]
        dsimp only [d]
        split <;> omega
    exact ⟨D, constrained_of_legal N legal hd, fun _ k => uniq _ k.1⟩

/-- In a finite phylogenetic network with a fixed root edge and a constrained orientation,
deleting every original vertex of prescribed indegree at least two leaves an undirected forest.
This is a statement about the original graph, before subdivision of the root edge.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4,
Proposition 1(iii) and Proposition 2(iii). -/
theorem IsConstrainedOrientation.isAcyclic_induce {N : RootEdgeNetwork X G} {d : V → ℕ}
    {D : Option V → Option V → Prop} (h : N.IsConstrainedOrientation d D) :
    (G.induce {v | d v < 2}).IsAcyclic := by
  classical
  let : WellFounded D := h.1.2.1
  intro start p cycle
  let f (v : {v // d v < 2}) := WellFounded.rank D (some v.val)
  obtain ⟨z, hz, peak⟩ := p.support.toFinset.exists_max_image f
    ⟨start, List.mem_toFinset.mpr p.start_mem_support⟩
  have two := cycle.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hz)
  obtain ⟨u, hu, v, hv, ne⟩ := (Set.one_lt_ncard (s := p.toSubgraph.neighborSet z)).mp
    (by omega : 1 < (p.toSubgraph.neighborSet z).ncard)
  let lift (w : {v // d v < 2}) : Option V :=
    if s(z.val, w.val) = s(N.a, N.b) then none else some w.val
  have lift_inj : Function.Injective lift := by
    intro x y eqn
    apply Subtype.ext
    by_cases hx : s(z.val, x.val) = s(N.a, N.b) <;> by_cases hy : s(z.val, y.val) = s(N.a, N.b)
    · exact Sym2.congr_right.mp (hx.trans hy.symm)
    · simp only [lift, ite_eq_left hx, ite_eq_right hy, reduceCtorEq] at eqn
    · simp only [lift, ite_eq_right hx, ite_eq_left hy, reduceCtorEq] at eqn
    · exact Option.some.inj ((ite_eq_right hx).symm.trans (eqn.trans (ite_eq_right hy)))
  have parent (w : {v // d v < 2}) (hw : w ∈ p.toSubgraph.neighborSet z) :
      lift w ∈ univ.bipartiteBelow D (some z.val) := by
    apply (mem_bipartiteBelow _).mpr
    refine ⟨mem_univ _, ?_⟩
    have adj : G.Adj z.val w.val := p.toSubgraph.adj_sub hw
    by_cases e : s(z.val, w.val) = s(N.a, N.b)
    · rw [show lift w = none from ite_eq_left e]
      have a := (root_adj N z.val).2 ((Sym2.eq_iff.mp e).imp And.left And.left)
      rcases h.1.1.2 _ _ a with q | q
      · exact q.1
      · have pos := Finset.card_pos.mpr ⟨some z.val, (mem_bipartiteBelow _).mpr ⟨mem_univ _, q.1⟩⟩
        rw [h.1.2.2] at pos
        exact False.elim ((Nat.not_lt_zero _) pos)
    · rw [show lift w = some w.val from ite_eq_right e]
      have a := (old_adj N z.val w.val).2 ⟨adj, e⟩
      rcases h.1.1.2 _ _ a with q | q
      · have mem := p.mem_support_of_adj_toSubgraph (p.toSubgraph.symm.symm _ _ hw)
        exact False.elim ((not_lt_of_ge (peak w (List.mem_toFinset.mpr mem)))
          (WellFounded.rank_lt_of_rel q.1))
      · exact q.1
  have le : ({lift u, lift v} : Finset (Option V)) ⊆ univ.bipartiteBelow D (some z.val) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact parent _ hu
    · exact parent _ hv
  have cnt := card_le_card le
  rw [card_pair (lift_inj.ne ne), h.1.2.2] at cnt
  exact (not_lt_of_ge cnt) z.property

/-! ### An orientable network satisfying the cardinality-only cut condition -/

private abbrev Ten := Fin 10

private def tenEdges : List (Ten × Ten) :=
  [(0, 1), (1, 2), (1, 4), (2, 3), (2, 4), (4, 5), (5, 6), (5, 8), (6, 7), (6, 8), (8, 9)]

private abbrev tenRel (u v : Ten) : Prop := (u, v) ∈ tenEdges

private instance : DecidableRel tenRel := fun u v => inferInstanceAs (Decidable ((u, v) ∈ tenEdges))

private abbrev tenGraph : SimpleGraph Ten := fromRel tenRel

private theorem ten_connected : tenGraph.Preconnected := by
  have prev : ∀ v : Ten, v ≠ 0 → ∃ u : Ten, u.val < v.val ∧ tenGraph.Adj u v := by decide
  have reach (v : Ten) : tenGraph.Reachable 0 v := by
    induction v using (measure Fin.val).wf.induction with
    | h v ih =>
      by_cases e : v = 0
      · subst v; exact .rfl
      · obtain ⟨u, lt, adj⟩ := prev v e
        exact (ih u lt).trans adj.reachable
  exact fun u v => (reach u).symm.trans (reach v)

-- In vertex order: leaf x, tree vertices a and b, leaf y, reticulation r,
-- tree vertices d and f, leaf u, reticulation s, and leaf w. Insert the root on x–a.
private def tenNetwork : RootEdgeNetwork {v // tenGraph.degree v = 1} tenGraph where
  a := 0
  b := 1
  rootEdge := by decide
  connected := ten_connected
  noTwo := by decide
  labels := Equiv.refl _
  taxaNonempty := ⟨⟨0, by decide⟩⟩

private abbrev retics : Finset Ten := {4, 8}

private abbrev demand (v : Ten) : ℕ := if v ∈ retics then 2 else 1

private abbrev topo : Option Ten → ℕ := Option.elim' 0 fun v => v.val + 1

private abbrev forward (u v : Option Ten) : Prop := tenNetwork.subdivision.Adj u v ∧ topo u < topo v

private theorem pred_count {W : Type*} [Fintype W] (D : W → W → Prop) [DecidableRel D] (v : W) :
    (univ.bipartiteBelow D v).card = (univ.filter fun u => D u v).card := by
  congr 1
  ext u
  simp only [mem_bipartiteBelow, mem_filter]

private theorem ten_oriented : tenNetwork.IsConstrainedOrientation demand forward := by
  apply constrained_of_legal tenNetwork (by decide)
  refine ⟨?_, Subrelation.wf (fun {_ _} h => h.2) (measure topo).wf, ?_⟩
  · unfold IsOrientation
    decide
  · simp only [pred_count]
    decide

private abbrev removedArc (u v : Option Ten) : Prop := (u = some 1 ∨ u = some 2) ∧ v = some 4

private instance : DecidableRel removedArc := fun u v =>
  inferInstanceAs (Decidable ((u = some 1 ∨ u = some 2) ∧ v = some 4))

private abbrev cutGraph : SimpleGraph (Option Ten) := fromRel removedArc

/-- There is a binary phylogenetic network on ten vertices with eleven edges, a root edge and
two prescribed reticulations whose rooted acyclic orientation exists uniquely. Nevertheless,
two deleted edges separate both reticulations from the root, each meeting exactly one marked
reticulation. One of the two marks meets no deleted edge. Thus equality of the two cardinalities
does not replace the per-reticulation incidence clause. The witness is constructed here.
Sources:
- Huber et al., *Rooting for phylogenetic networks*, arXiv:1906.07430v1, Definition 2.
- Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Definition 2
  and Theorem 3 (the edge-incidence and cardinality-only formulation tested here). -/
theorem exists_orientable_with_cardinality_cut :
    ∃ (H : SimpleGraph (Fin 10)) (dec : DecidableRel H.Adj),
      letI := dec
      ∃ (N : RootEdgeNetwork {v // H.degree v = 1} H) (R : Finset (Fin 10))
        (C : SimpleGraph (Option (Fin 10))),
        (∀ v, H.degree v = 1 ∨ H.degree v = 3) ∧ H.edgeFinset.card = 11 ∧ R.card = 2 ∧
        (∃! D, N.IsConstrainedOrientation (fun v => if v ∈ R then 2 else 1) D) ∧
        N.subdivision.IsMarkedEdgeCut none (R.map Function.Embedding.some) C ∧
        C.edgeSet.ncard = R.card ∧ ∃ r ∈ R, (univ.bipartiteBelow C.Adj (some r)).card = 0 := by
  refine ⟨tenGraph, inferInstance, tenNetwork, retics, cutGraph, by decide, ?_, by decide,
    ⟨forward, ten_oriented, fun _ h => h.1.unique ten_oriented.1⟩, ?_, ?_, ?_⟩
  · have sum : ∑ v, tenGraph.degree v = 22 := by decide
    have hh := tenGraph.sum_degrees_eq_twice_card_edges
    omega
  · refine ⟨⟨some 4, by decide⟩, ?_, ?_, ?_⟩
    · intro u v
      exact (by decide : ∀ u v, cutGraph.Adj u v → tenNetwork.subdivision.Adj u v) u v
    · refine ⟨({some 4, some 5, some 6, some 7, some 8, some 9} : Finset (Option Ten)),
        by decide, by decide, by decide⟩
    · decide
  · rw [← cutGraph.coe_edgeFinset, Set.ncard_coe_finset]
    decide
  · exact ⟨8, by decide, by rw [pred_count]; decide⟩

end RootEdgeNetwork

end Domains.Biology.Phylogenetics
