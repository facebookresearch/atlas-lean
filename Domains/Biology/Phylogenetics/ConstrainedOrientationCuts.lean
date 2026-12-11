/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.IndegreeOrientation
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators

/-!
# Constrained orientation of undirected phylogenetic networks

The root is a new vertex on a designated edge. In the binary specialization, the prescribed
reticulations each require two incoming arcs. A cut then has one deleted edge at each marked
reticulation, not just the same number of marked vertices and deleted edges.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics

open SimpleGraph Finset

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

private theorem root_adj (N : RootEdgeNetwork X G) (v : V) :
    N.subdivision.Adj none (some v) ↔ v = N.a ∨ v = N.b := by
  simp [subdivision, sup_adj, map_adj, edge_adj]

private theorem old_adj (N : RootEdgeNetwork X G) (u v : V) :
    N.subdivision.Adj (some u) (some v) ↔ G.Adj u v ∧ s(u,v) ≠ s(N.a,N.b) := by
  simp [subdivision, sup_adj, map_adj, edge_adj]

instance (N : RootEdgeNetwork X G) [DecidableEq V] : DecidableRel N.subdivision.Adj := by
  intro u v
  cases u <;> cases v
  · exact isFalse (N.subdivision.loopless.irrefl _)
  · rw [root_adj]; infer_instance
  · rw [N.subdivision.adj_comm, root_adj]; infer_instance
  · rw [old_adj]; infer_instance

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

private theorem subdiv_card (N : RootEdgeNetwork X G) [DecidableEq V] :
    N.subdivision.edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  let H := G.deleteEdges ({s(N.a, N.b)} : Finset (Sym2 V))
  let K := H.map Function.Embedding.some
  have fresh (v : V) : ¬K.Adj none (some v) := by simp [K, map_adj]
  have bne : N.b ≠ N.a := N.rootEdge.ne.symm
  have fresh' : ¬(K ⊔ edge none (some N.a)).Adj none (some N.b) := by
    simp [sup_adj, fresh, edge_adj, bne]
  have he : s(N.a, N.b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr N.rootEdge
  have erase : H.edgeFinset.card + 1 = G.edgeFinset.card := by
    simpa [H, G.edgeFinset_deleteEdges, sdiff_singleton_eq_erase] using card_erase_add_one he
  change (K ⊔ edge none (some N.a) ⊔ edge none (some N.b)).edgeFinset.card = _
  rw [card_edgeFinset_sup_edge _ fresh' (by simp), card_edgeFinset_sup_edge _ (fresh _) (by simp)]
  simpa only [K, card_edgeFinset_map, erase]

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
      · simpa only [h, w, if_pos rfl, mem_neighborFinset] using N.rootEdge
      · simpa only [h, w, if_neg N.rootEdge.ne.symm, mem_neighborFinset] using N.rootEdge.symm
    have eqn : N.subdivision.neighborFinset (some v) =
        insert none (((G.neighborFinset v).erase w).map Function.Embedding.some) := by
      ext x
      cases x with
      | none => simpa [mem_neighborFinset, N.subdivision.adj_comm (some v) none, root_adj] using hv
      | some x =>
        simp only [mem_neighborFinset, old_adj, mem_insert, reduceCtorEq, false_or, mem_map,
          Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, mem_erase]
        rw [Sym2.eq_iff]
        rcases hv with h | h <;> simp_all [w, N.rootEdge.ne, N.rootEdge.ne.symm, and_comm]
    rw [← card_neighborFinset_eq_degree, eqn, card_insert_of_notMem (by simp), card_map]
    exact card_erase_add_one hw
  · have eqn : N.subdivision.neighborFinset (some v) =
        (G.neighborFinset v).map Function.Embedding.some := by
      ext x
      cases x with
      | none => simp [mem_neighborFinset, N.subdivision.adj_comm (some v) none, root_adj, hv]
      | some x => simp [mem_neighborFinset, old_adj, Sym2.eq_iff, not_or.mp hv |>.1,
                      not_or.mp hv |>.2]
    rw [← card_neighborFinset_eq_degree, eqn, card_map, card_neighborFinset_eq_degree]

/-- A directed relation on the subdivision of a finite edge-rooted phylogenetic network is a
constrained orientation for `d` when it is acyclic, directs every edge exactly once, gives the
fresh root indegree zero and outdegree two and each original vertex indegree `d v > 0`, and
has the original leaves as its only sinks, each of indegree one. No original vertex has both
indegree and outdegree one.
Sources: Huber et al., *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, §§2–3. -/
def IsConstrainedOrientation (N : RootEdgeNetwork X G) (d : V → ℕ)
    (D : Option V → Option V → Prop) : Prop :=
  N.subdivision.IsIndegreeOrientation (Option.elim' 0 d) D ∧
    (arcPredecessors (fun u v => D v u) none).card = 2 ∧
    ∀ v, 0 < d v ∧ ((arcPredecessors (fun u w => D w u) (some v)).card = 0 ↔ G.degree v = 1) ∧
      (G.degree v = 1 → d v = 1) ∧
      ¬(d v = 1 ∧ (arcPredecessors (fun u w => D w u) (some v)).card = 1)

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
Sources: Huber et al., *Rooting for phylogenetic networks*, arXiv:1906.07430v1, Definition 2
(per-reticulation incidence); *Orienting undirected phylogenetic networks*, arXiv:1906.07430v4,
Definition 1 specialized to binary demands. -/
def IsReticulationCut (N : RootEdgeNetwork X G) (R : Finset V) (M : Finset (Option V))
    (C : SimpleGraph (Option V)) : Prop :=
  N.subdivision.IsMarkedEdgeCut none M C ∧ M ⊆ R.map Function.Embedding.some ∧
    ∀ v ∈ M, (arcPredecessors C.Adj v).card = 1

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
        · simp only [Option.elim', if_neg mem] at hi
          omega
    · intro v hv
      obtain ⟨lo, hi⟩ := deg v hv
      cases v with
      | none => exact False.elim ((Nat.not_lt_zero _) hi)
      | some v => simp only [Option.elim'] at hi; split at hi <;> omega
  · rintro ⟨h, sub, one⟩
    refine ⟨h, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_map.mp (sub hv)
    change 0 < (arcPredecessors C.Adj (some w)).card ∧
      (arcPredecessors C.Adj (some w)).card < (if w ∈ R then 2 else 1)
    rw [one (some w) hv, if_pos hw]
    decide

/-- In a finite binary phylogenetic network with a specified root edge, let `R` be any set of
prescribed reticulations. The unique acyclic orientation giving indegree two on `R` and one
elsewhere exists exactly when there is no reticulation cut (one cut edge at each mark) and
`|R| = |E| + 1 − |V|`. The latter ordering of natural subtraction includes trees correctly.
Sources: Huber et al., *Rooting for phylogenetic networks*, arXiv:1906.07430v1, Definition 2;
*Orienting undirected phylogenetic networks*, arXiv:1906.07430v4, Theorem 3 with the
per-reticulation incidence condition of the binary specialization of Definition 1. -/
theorem existsUnique_binaryOrientation_iff (N : RootEdgeNetwork X G) [DecidableEq V]
    (binary : ∀ v, G.degree v = 1 ∨ G.degree v = 3) (R : Finset V) :
    (∃! D, N.IsConstrainedOrientation (fun v => if v ∈ R then 2 else 1) D) ↔
      (¬∃ M C, N.IsReticulationCut R M C) ∧ R.card = G.edgeFinset.card + 1 - Fintype.card V := by
  classical
  let d (v : V) := if v ∈ R then 2 else 1
  have pos (v : Option V) (hv : v ≠ none) : 0 < Option.elim' 0 d v := by
    cases v <;> simp_all [Option.elim', d] <;> split <;> decide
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
      · rw [if_pos h]
        have hpos := pos (some v) (by simp)
        change 0 < d v at hpos
        omega
      · rw [if_neg (by omega)]
        dsimp only [d]
        split <;> omega
    exact ⟨D, constrained_of_legal N legal hd, fun _ k => uniq _ k.1⟩

end RootEdgeNetwork

end Domains.Biology.Phylogenetics
