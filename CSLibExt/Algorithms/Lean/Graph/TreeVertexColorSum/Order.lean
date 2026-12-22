/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum.Table
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary

/-!
# Obtaining the leaf order from the original graph

Starting from the designated root, discover a new vertex only along an original edge.
Reverse discovery order is a leaf order for the discovered links. Accept it only if all
vertices and all original edges are covered. Thus the coloring algorithm cannot ignore an
extra cycle edge or a disconnected component.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexColorSum

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def links (es : List (Fin n × Fin n)) := (es.map (fun (x,y) => s(x,y))).toFinset
private theorem member {u v : Fin n} {es} : s(u,v) ∈ links es ↔ (u,v) ∈ es ∨ (v,u) ∈ es := by
  simp only [links,List.mem_toFinset,List.mem_map]; constructor
  · rintro ⟨⟨a,b⟩,m,eq⟩; rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl m
    · exact .inr m
  · rintro (m | m)
    · exact ⟨_,m,rfl⟩
    · exact ⟨_,m,Sym2.eq_swap⟩

private def findEdge (S : Finset (Fin n)) :=
  ((List.finRange n).product (List.finRange n)).find? fun (x,y) =>
    decide (x ∉ S ∧ y ∈ S ∧ G.Adj x y)
private def grow (r : Fin n) : ℕ → List (Fin n × Fin n) → List (Fin n × Fin n)
  | 0,es => es
  | k+1,es => match findEdge G (support r es) with
    | none => es
    | some e => grow r k (e::es)

private lemma chosen {S : Finset (Fin n)} {e} (h : findEdge G S = some e) :
    e.1 ∉ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2 := by
  unfold findEdge at h; have m := List.find?_some h; exact of_decide_eq_true m

private def Good (r : Fin n) (es : List (Fin n × Fin n)) :=
  LeafOrder r es ∧ r ∈ support r es ∧ links es ⊆ G.edgeFinset ∧
    (links es).card + 1 = (support r es).card ∧ ∀ x ∈ support r es, G.Reachable r x

private theorem empty_good (r : Fin n) : Good G r [] := by
  exact ⟨trivial,by simp [support],by simp [links],by simp [links,support],by
    intro x m; obtain rfl := mem_singleton.mp m; exact Reachable.rfl⟩

private theorem extend_good {r es x y} (ok : Good G r es) (new : x ∉ support r es)
    (old : y ∈ support r es) (adj : G.Adj x y) : Good G r ((x,y)::es) := by
  obtain ⟨ord,root,original,size,reach⟩ := ok
  have miss : s(x,y) ∉ links es := fun m => (member.mp m).elim
    (fun h => new (endpoints ord h).1) (fun h => new (endpoints ord h).2)
  have ins : links ((x,y)::es) = insert s(x,y) (links es) := by simp [links]
  refine ⟨⟨new,old,ord⟩,mem_insert_of_mem root,
    ins ▸ insert_subset (mem_edgeFinset.mpr adj) original,
    ?_,?_⟩
  · rw [ins,card_insert_of_notMem miss,support,card_insert_of_notMem new,size]
  · intro v m; rcases mem_insert.mp m with rfl | mv
    · exact (reach y old).trans adj.symm.reachable
    · exact reach v mv

private theorem grow_good (r : Fin n) (k es) (h : Good G r es) : Good G r (grow G r k es) := by
  induction k generalizing es with
  | zero => exact h
  | succ k ih =>
    rw [grow]; split
    next => exact h
    next e he =>
      obtain ⟨u,v⟩ := e; have z := chosen G he; exact ih _ (extend_good G h z.1 z.2.1 z.2.2)

private theorem spans (r : Fin n) (k es) (h : Good G r es) (con : G.Connected)
    (room : n - (support r es).card ≤ k) : support r (grow G r k es) = univ := by
  induction k generalizing es with
  | zero =>
    change support r es = univ; apply eq_univ_of_card; rw [Fintype.card_fin]
    have bd := card_le_univ (support r es); rw [Fintype.card_fin] at bd; omega
  | succ k ih =>
    rw [grow]; split
    next no =>
      apply eq_univ_of_forall; intro v; by_contra out
      obtain ⟨y,hy,x,hx,adj⟩ := con.preconnected.exists_adj_of_mem_of_notMem
        (s := (support r es : Set (Fin n))) h.2.1 out
      change y ∈ support r es at hy; change x ∉ support r es at hx
      have deny := List.find?_eq_none.mp no (x,y) (by simp); simp [hy,hx,adj.symm] at deny
    next e he =>
      obtain ⟨x,y⟩ := e; obtain ⟨out,old,adj⟩ := chosen G he
      apply ih _ (extend_good G h out old adj); simp only [support,card_insert_of_notMem out]; omega

private theorem complete_iff (r : Fin n) :
    let es := grow G r n []
    (support r es = univ ∧ links es = G.edgeFinset) ↔ G.IsTree := by
  obtain ⟨_,_,sub,size,reach⟩ := grow_good G r n _ (empty_good G r)
  constructor
  · rintro ⟨all,orig⟩
    have con := (connected_iff_exists_forall_reachable G).mpr
      ⟨r,fun v => reach _ (all ▸ mem_univ v)⟩
    apply isTree_iff_connected_and_card.mpr; refine ⟨con,?_⟩
    rw [all,orig] at size; simpa [edgeFinset_card,Nat.card_eq_fintype_card] using size
  · intro tree; have all := spans G r n [] (empty_good G r) tree.connected (Nat.sub_le ..)
    refine ⟨all,eq_of_subset_of_card_le sub ?_⟩
    rw [all,card_univ,Fintype.card_fin] at size
    have total := tree.card_edgeFinset; rw [Fintype.card_fin] at total; omega

/-- **Recover a leaf order covering the original tree.** Return child-parent links
in elimination order. Reject graphs with an unseen vertex or an unrepresented edge rather
than silently optimizing a spanning tree of a different graph.

Source: Ito et al., [§3.3](https://arxiv.org/pdf/2509.15080v1#page=11), use a rooted tree.
The recognition and conversion from an ordinary graph are proved here. -/
def leafOrder? (r : Fin n) : Option (List (Fin n × Fin n)) :=
  let es := grow G r n []
  if support r es = univ ∧ links es = G.edgeFinset then some es else none

/-- **Original-graph certificate for the leaf order.** The covered vertices are all
vertices; recorded links in either orientation are exactly the input graph's adjacencies.
Failure means that the input is not a tree.

Source: proved here for the rooted tree required in Ito et al.,
[§3.3, proof of Theorem 7](https://arxiv.org/pdf/2509.15080v1#page=11). -/
theorem leafOrder_spec (r : Fin n) : match leafOrder? G r with
    | none => ¬ G.IsTree
    | some es => G.IsTree ∧ LeafOrder r es ∧ support r es = univ ∧
        ∀ x y, G.Adj x y ↔ (x,y) ∈ es ∨ (y,x) ∈ es := by
  by_cases h : support r (grow G r n []) = univ ∧ links (grow G r n []) = G.edgeFinset
  · simp only [leafOrder?,ite_eq_left h]; refine ⟨(complete_iff G r).mp h,
      (grow_good G r n _ (empty_good G r)).1,h.1,?_⟩
    intro x y; rw [← member,h.2,mem_edgeFinset,G.mem_edgeSet]
  · simpa only [leafOrder?,ite_eq_right h] using mt (complete_iff G r).mpr h

end Cslib.Algorithms.Lean.TreeVertexColorSum
