/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import MathlibExt.Combinatorics.SimpleGraph.MaximalPathSupports

/-! # Zig-zag trails in digraphs -/

@[expose] public section

namespace Digraph

variable {V : Type*} (G : Digraph V)

/-- The arcs of a digraph are its ordered adjacent pairs, with tail first and head second.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §2, https://doi.org/10.1137/19M1297403. -/
abbrev Arc := {e : V × V // G.Adj e.1 e.2}

/-- Two distinct arcs of a digraph are adjacent in its zig-zag graph when their tails agree
or their heads agree. Sharing the head of one arc with the tail of the other does not suffice.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, https://doi.org/10.1137/19M1297403. -/
def zigZagGraph : SimpleGraph G.Arc where
  Adj e f := e ≠ f ∧ (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The incoming arcs at a vertex are the arcs whose head is that vertex.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §2, https://doi.org/10.1137/19M1297403. -/
def incoming (v : V) : Set G.Arc := {e | e.val.2 = v}

/-- The outgoing arcs at a vertex are the arcs whose tail is that vertex.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §2, https://doi.org/10.1137/19M1297403. -/
def outgoing (v : V) : Set G.Arc := {e | e.val.1 = v}

/-- If every vertex of a finite digraph has at most two incoming and at most two outgoing arcs,
then each arc has at most two neighbors in the zig-zag graph: at most one other arc at its head
and at most one other arc at its tail.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, proof of Theorem 4.2, https://doi.org/10.1137/19M1297403. -/
theorem ncard_zigZag_neighbors_le_two [Finite V]
    (hi : ∀ v, (G.incoming v).ncard ≤ 2) (ho : ∀ v, (G.outgoing v).ncard ≤ 2) (e : G.Arc) :
    (G.zigZagGraph.neighborSet e).ncard ≤ 2 := by
  let I := G.incoming e.val.2
  let O := G.outgoing e.val.1
  have heI : e ∈ I := rfl
  have heO : e ∈ O := rfl
  have hsub : G.zigZagGraph.neighborSet e ⊆ (I \ {e}) ∪ (O \ {e}) := by
    rintro f ⟨hne, h | h⟩
    · exact Or.inr ⟨h.symm, fun he => hne he.symm⟩
    · exact Or.inl ⟨h.symm, fun he => hne he.symm⟩
  calc
    _ ≤ _ := Set.ncard_le_ncard hsub
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem heI, Set.ncard_sdiff_singleton_of_mem heO]
      have h₁ : I.ncard ≤ 2 := hi _
      have h₂ : O.ncard ≤ 2 := ho _
      omega

/-- In a finite digraph with all in- and out-degrees at most two, an arc set is maximal among
sets admitting an ordering of distinct arcs in which consecutive arcs have equal heads or equal
tails if and only if it is a connected component of the zig-zag graph.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Theorem 4.2, https://doi.org/10.1137/19M1297403
(the proof only needs the degree bounds). -/
theorem maximal_zigZag_iff [Finite V] (hi : ∀ v, (G.incoming v).ncard ≤ 2)
    (ho : ∀ v, (G.outgoing v).ncard ≤ 2) (S : Set G.Arc) :
    Maximal G.zigZagGraph.IsPathSupport S ↔ ∃ C : G.zigZagGraph.ConnectedComponent, C.supp = S :=
  SimpleGraph.maximal_isPathSupport_iff (G.ncard_zigZag_neighbors_le_two hi ho)

/-- The chosen end of an arc: `true` means its head and `false` its tail.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, https://doi.org/10.1137/19M1297403. -/
def Arc.endAt (head : Bool) (e : G.Arc) : V := if head then e.val.2 else e.val.1

/-- In a list of arcs, consecutive equal endpoints alternate between heads and tails, starting
with heads when `head` is true. Empty and singleton lists have no junctions to check.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, https://doi.org/10.1137/19M1297403. -/
def Alternates (head : Bool) : List G.Arc → Prop
  | [] | [_] => True
  | a :: b :: t => Arc.endAt G head a = Arc.endAt G head b ∧ G.Alternates (!head) (b :: t)

private lemma one_of_two {A B : Type*} [Finite A] (f : A → B) (h₂ : ∀ v, {a | f a = v}.ncard ≤ 2)
    {x y z : A} (hne : x ≠ y) (hxy : f x = f y) (hxz : f x = f z) : z = x ∨ z = y := by
  have hsub : ({x, y} : Set A) ⊆ {a | f a = f x} := by
    intro u hu
    rcases hu with h | h
    · exact h ▸ rfl
    · exact (show u = y from h) ▸ hxy.symm
  have he := Set.eq_of_subset_of_ncard_le hsub ((h₂ _).trans (Set.ncard_pair hne).ge)
  exact (show z ∈ ({x, y} : Set A) by rw [he]; exact hxz.symm)

private lemma alternate_from [Finite V] (hi : ∀ v, (G.incoming v).ncard ≤ 2)
    (ho : ∀ v, (G.outgoing v).ncard ≤ 2) (s : Bool) (a b : G.Arc) (t : List G.Arc)
    (hn : (a :: b :: t).Nodup) (hc : (a :: b :: t).IsChain G.zigZagGraph.Adj)
    (hab : Arc.endAt G s a = Arc.endAt G s b) : G.Alternates s (a :: b :: t) := by
  refine ⟨hab, ?_⟩
  cases t with
  | nil => trivial
  | cons c t =>
    have htail := (List.isChain_cons_cons.mp hc).2
    have hbc := (List.isChain_cons_cons.mp htail).1
    have hab' : a ≠ b := fun he => (List.nodup_cons.mp hn).1 (he ▸ List.mem_cons_self)
    have hac' : c ≠ a := fun he => (List.nodup_cons.mp hn).1
      (he ▸ List.mem_cons_of_mem b List.mem_cons_self)
    have hbc' : c ≠ b := fun he => (List.nodup_cons.mp hn.tail).1 (he ▸ List.mem_cons_self)
    apply alternate_from G hi ho (!s) b c t hn.tail htail
    cases s with
    | false =>
      rcases hbc.2 with h | h
      · exact False.elim ((one_of_two (fun e : G.Arc => e.val.1) ho hab' hab (hab.trans h)).elim
          hac' hbc')
      · exact h
    | true =>
      rcases hbc.2 with h | h
      · exact h
      · exact False.elim ((one_of_two (fun e : G.Arc => e.val.2) hi hab' hab (hab.trans h)).elim
          hac' hbc')

private lemma chain_support {A : Type*} {J : SimpleGraph A} {a b : A} (p : J.Walk a b) :
    p.support.IsChain J.Adj := by
  induction p with
  | nil => simp
  | cons h p ih =>
    cases p with
    | nil => simpa using h
    | cons h' q => exact List.isChain_cons_cons.mpr ⟨h, ih⟩

/-- Every zig-zag component in a finite digraph with at most two incoming and two outgoing
arcs per vertex has a duplicate-free list of exactly its arcs in which consecutive junctions
alternate strictly between equal heads and equal tails. The ambient vertices may repeat.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1 and Theorem 4.2,
https://doi.org/10.1137/19M1297403. -/
theorem exists_alternating_order [Finite V] (hi : ∀ v, (G.incoming v).ncard ≤ 2)
    (ho : ∀ v, (G.outgoing v).ncard ≤ 2) (C : G.zigZagGraph.ConnectedComponent) :
    ∃ (l : List G.Arc) (head : Bool), l.Nodup ∧ (∀ e, e ∈ l ↔ e ∈ C.supp) ∧
      G.Alternates head l := by
  obtain ⟨a, b, p, hp, he⟩ := ((G.maximal_zigZag_iff hi ho _).mpr ⟨C, rfl⟩).1
  have hc := chain_support p
  have hd := hp.support_nodup
  have hmem (e : G.Arc) : e ∈ p.support ↔ e ∈ C.supp := he ▸ p.mem_verts_toSubgraph.symm
  generalize hl : p.support = l at hc hd hmem
  cases l with
  | nil => exact ⟨[], true, hd, hmem, trivial⟩
  | cons x xs =>
    cases xs with
    | nil => exact ⟨[x], true, hd, hmem, trivial⟩
    | cons y t =>
      rcases (List.isChain_cons_cons.mp hc).1.2 with h | h
      · exact ⟨_, false, hd, hmem, alternate_from G hi ho false x y t hd hc h⟩
      · exact ⟨_, true, hd, hmem, alternate_from G hi ho true x y t hd hc h⟩

end Digraph
