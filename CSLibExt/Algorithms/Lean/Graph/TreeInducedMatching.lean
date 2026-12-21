/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeInducedMatching.Join
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary

/-!
# Maximum-weight induced matching on the original tree

First grow a rooted tree using only edges of the input. Verify that every vertex and edge was
recovered: extra edges would change the induced condition. The unrestricted boundary witness
then yields a globally optimal set of original undirected edges, not a matching in a relaxation.
-/

public section

namespace Cslib.Algorithms.Lean.TreeInducedMatching

open Finset SimpleGraph

variable {V W : Type*} [DecidableEq V] {n : ℕ}

private def graft (T : FreeMagma V) (parent new : V) : FreeMagma V :=
  match T with
  | .of x => .of x * .of new
  | .mul A B => if parent ∈ verts A then graft A parent new * B else A * graft B parent new

private lemma graft_spec (T : FreeMagma V) (valid : Proper T) {p v : V} (old : p ∈ verts T)
    (fresh : v ∉ verts T) :
    let T' := graft T p v
    Proper T' ∧ root T' = root T ∧ verts T' = insert v (verts T) ∧
      edges T' = insert s(p, v) (edges T) := by
  induction T using FreeMagma.rec with
  | of x =>
    have eq : p = x := mem_singleton.mp old; subst p
    have ne : v ≠ x := fun e => fresh (e ▸ mem_singleton_self x)
    simpa [graft,Proper,verts,root,edges,Ne.symm ne] using (Finset.pair_comm x v)
  | mul A B ia ib =>
    have l : v ∉ verts A := fun m => fresh (mem_union_left _ m)
    have r : v ∉ verts B := fun m => fresh (mem_union_right _ m)
    by_cases side : p ∈ verts A
    · obtain ⟨h,rt,vs,es⟩ := ia valid.1 side l
      have separate := disjoint_insert_left.mpr ⟨r,valid.2.2⟩
      change Proper (graft (FreeMagma.mul A B) p v) ∧ _
      simp [graft,side,Proper,verts,root,edges,h,rt,vs,es,valid.2.1,separate,insert_comm]
    · obtain ⟨h,rt,vs,es⟩ := ib valid.2.1 ((mem_union.mp old).resolve_left side) r
      have separate := disjoint_insert_right.mpr ⟨l,valid.2.2⟩
      simp [graft,side,Proper,verts,root,edges,h,rt,vs,es,valid.1,separate,insert_comm]

private def extend? (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :=
  ((List.finRange n).product (List.finRange n)).find? fun (p,v) =>
    decide (p ∈ S ∧ v ∉ S ∧ G.Adj p v)

private lemma good_edge {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {S : Finset (Fin n)} {q}
    (h : extend? G S = some q) : q.1 ∈ S ∧ q.2 ∉ S ∧ G.Adj q.1 q.2 := by
  unfold extend? at h; have yes := List.find?_some h; exact of_decide_eq_true yes

private lemma exhausted {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hg : G.Connected)
    {S : Finset (Fin n)} (non : S.Nonempty) (h : extend? G S = none) : S = univ := by
  apply eq_univ_of_forall; intro y; by_contra hy; obtain ⟨v,hv⟩ := non
  obtain ⟨x,hx,z,hz,adj⟩ := hg.preconnected.exists_adj_of_mem_of_notMem (s := (S : Set _)) hv hy
  have miss := List.find?_eq_none.mp h (x,z) (by simp)
  change x ∈ S at hx; change z ∉ S at hz; simp [hx,hz,adj] at miss

private def build (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ → FreeMagma (Fin n) →
    FreeMagma (Fin n)
  | 0,T => T
  | k+1,T => match extend? G (verts T) with
    | none => T
    | some q => build G k (graft T q.1 q.2)

private def Good (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n)
    (T : FreeMagma (Fin n)) :=
  Proper T ∧ edges T ⊆ G.edgeFinset ∧ (∀ x ∈ verts T, G.Reachable r x) ∧
    (edges T).card + 1 = (verts T).card

private theorem build_good (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (k : ℕ)
    (T : FreeMagma (Fin n)) (h : Good G r T) : Good G r (build G k T) := by
  induction k generalizing T with
  | zero => exact h
  | succ k ih =>
    rw [build]; split
    · exact h
    next q eq =>
      obtain ⟨old,fresh,adj⟩ := good_edge eq
      obtain ⟨proper,_,vs,es⟩ := graft_spec T h.1 old fresh
      have new : s(q.1, q.2) ∉ edges T := fun m => fresh (endpoint T m (by simp))
      apply ih; refine ⟨proper,?_,?_,?_⟩
      · rw [es]; exact insert_subset (mem_edgeFinset.mpr adj) h.2.1
      · rw [vs]; intro x hx; rcases mem_insert.mp hx with rfl | m
        · exact (h.2.2.1 _ old).trans adj.reachable
        · exact h.2.2.1 _ m
      · rw [vs,es,card_insert_of_notMem fresh,card_insert_of_notMem new,← h.2.2.2]

private theorem spanning (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hg : G.Connected) (k : ℕ)
    (T : FreeMagma (Fin n)) (h : Proper T) (room : n - (verts T).card ≤ k) :
    verts (build G k T) = univ := by
  induction k generalizing T with
  | zero =>
    change verts T = univ; apply eq_univ_of_card; simp only [Fintype.card_fin]
    have bound := card_le_univ (verts T); simp only [Fintype.card_fin] at bound; omega
  | succ k ih =>
    rw [build]; split
    next no => exact exhausted hg ⟨_,root_mem _⟩ no
    next q eq =>
      obtain ⟨old,fresh,_⟩ := good_edge eq
      obtain ⟨proper,_,vs,_⟩ := graft_spec T h old fresh
      exact ih _ proper (by rw [vs,card_insert_of_notMem fresh]; omega)

/-- **Maximum-weight tree induced matching.** From a graph and a starting vertex,
return a weight and a set of original undirected edges. If adding a fixed weight preserves
order, this set attains the maximum; signed integers and reals are allowed. A nontree is
rejected even when its spanning tree has a valid induced matching of its own.

Source: Kloks, Ung and Wang, [§3, Theorem 5](https://arxiv.org/pdf/1110.3583v2#page=5), for
maximum cardinality on trees. This solver maximizes additive weights and returns the edges. -/
def solve (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [AddCommMonoid W] [LinearOrder W]
    (w : Sym2 (Fin n) → W) (r : Fin n) : Option (W × Finset (Sym2 (Fin n))) :=
  let T := build G n (.of r)
  if verts T = univ ∧ edges T = G.edgeFinset then some (table w T).any else none

/-- **The reported matching is induced and globally heaviest.** On a tree the output
has no endpoint collisions and no original edge between endpoints of different selected
edges. Its reported weight is attained and is at least the weight of every other induced
matching. Failure means the graph is not a tree, not that it has no induced matching.

Source: Kloks et al., [§3, Theorem 5](https://arxiv.org/pdf/1110.3583v2#page=5), for the
unweighted objective. Original-edge recognition, signed weights and attainment are proved here. -/
theorem solve_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] (w : Sym2 (Fin n) → W) (r : Fin n) :
    match solve G w r with
    | none => ¬ G.IsTree
    | some (c,M) => G.IsTree ∧ Induced G.edgeFinset M ∧ (∑ e ∈ M, w e) = c ∧
        IsGreatest {k | ∃ N, Induced G.edgeFinset N ∧ ∑ e ∈ N, w e = k} c := by
  let T := build G n (.of r)
  have start : Good G r (.of r) := by simp [Good,Proper,edges,verts]
  have good : Good G r T := build_good G r n _ start
  by_cases fits : verts T = univ ∧ edges T = G.edgeFinset
  · rw [solve,ite_eq_left fits]
    have reach := G.connected_iff_exists_forall_reachable.mpr
      ⟨r,fun x => good.2.2.1 x (fits.1 ▸ mem_univ _)⟩
    have tree : G.IsTree := by
      apply isTree_iff_connected_and_card.mpr; refine ⟨reach,?_⟩
      rw [Nat.card_eq_fintype_card,← edgeFinset_card,← fits.2,good.2.2.2,fits.1,card_univ,
        Nat.card_eq_fintype_card]
    obtain ⟨ok,cost,_,best⟩ := (table_spec w T good.1).1
    rw [fits.2] at ok best
    refine ⟨tree,ok,cost.symm,⟨_,ok,cost.symm⟩,?_⟩; rintro _ ⟨N,ind,rfl⟩; exact best N ind trivial
  · rw [solve,ite_eq_right fits]; intro tree; apply fits
    have spn : verts T = univ := spanning G tree.connected n (.of r) trivial (by omega)
    have cnt := good.2.2.2; rw [spn,card_univ,Fintype.card_fin] at cnt
    have nE := tree.card_edgeFinset
    exact ⟨spn,eq_of_subset_of_card_le good.2.1 (by simp only [Fintype.card_fin] at nE; omega)⟩

/-- **Tree recognition by the solver.** The solver produces a result for every rooted
finite tree, including a single vertex, and only for trees.

Source: the tree case of Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5);
the recognition statement is proved here. -/
theorem solve_eq_none_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [AddCommMonoid W]
    [LinearOrder W] [IsOrderedAddMonoid W] (w : Sym2 (Fin n) → W) (r : Fin n) :
    solve G w r = none ↔ ¬ G.IsTree := by
  have spec := solve_spec G w r; cases eq : solve G w r with
  | none => rw [eq] at spec; exact ⟨fun _ => spec, fun _ => rfl⟩
  | some z => obtain ⟨c,M⟩ := z; rw [eq] at spec; exact ⟨nofun,fun no => (no spec.1).elim⟩

end Cslib.Algorithms.Lean.TreeInducedMatching
