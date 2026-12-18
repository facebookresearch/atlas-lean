/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.QueryMeasures
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# An all-edges query adversary for connectivity

Answer no if deleting a pair still allows a connected completion. Every yes answer is then
forced in all connected completions inside the remaining upper bound. If a tree stops, its
least completion must also be connected. A spanning tree containing any one still-possible
edge witnesses why that edge must already be forced at such a leaf.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, Theorem 11.4, p. 212, <https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace Cslib.QueryComplexity.ConnectivityAdversary

open Finset SimpleGraph StatMech.OSSS

private def bits {E : Type*} [DecidableEq E] (S : Finset E) (i : E) : Bool := decide (i ∈ S)

private theorem adversary {E : Type*} [DecidableEq E] (P : Finset E → Prop)
    (monoP : Monotone P) (basis : ∀ U, P U → ∀ e ∈ U, ∃ T ⊆ U, e ∈ T ∧ Minimal P T)
    (t : DecisionTree E) (L U : Finset E) (hLU : L ⊆ U) (hU : P U)
    (forced : ∀ S ⊆ U, P S → L ⊆ S)
    (correct : ∀ S, L ⊆ S → S ⊆ U → (t.eval (bits S) = true ↔ P S)) :
    ∃ X, L ⊆ X ∧ X ⊆ U ∧ P X ∧ U \ L ⊆ t.queried (bits X) := by
  classical
  induction t generalizing L U with
  | leaf b =>
    have hb : b = true := (correct U hLU Subset.rfl).2 hU
    have hL := (correct L Subset.rfl hLU).1 hb
    have eq : U ⊆ L := by
      intro e he; obtain ⟨T, hT, het, hm⟩ := basis U hU e he
      exact hm.le_of_le hL (forced T hT hm.prop) het
    exact ⟨L, Subset.rfl, hLU, hL, by simp [Finset.sdiff_eq_empty_iff_subset.mpr eq]⟩
  | node e yes no iy ino =>
    by_cases hkeep : P (U.erase e)
    · have hL : L ⊆ U.erase e := forced _ (erase_subset ..) hkeep
      obtain ⟨X, hX, hx, hp, q⟩ := ino L (U.erase e) hL hkeep
        (fun S hs hp ↦ forced S (hs.trans (erase_subset ..)) hp) (by
          intro S hl hs
          have he : e ∉ S := fun h ↦ (mem_erase.mp (hs h)).1 rfl
          simpa [DecisionTree.eval, bits, he] using correct S hl (hs.trans (erase_subset ..)))
      have he : e ∉ X := fun h ↦ (mem_erase.mp (hx h)).1 rfl
      refine ⟨X, hX, hx.trans (erase_subset ..), hp, ?_⟩
      simp only [DecisionTree.queried, bits, decide_eq_true_eq, he, ite_false]
      intro j hj; by_cases hje : j = e
      · exact mem_insert.mpr (.inl hje)
      · exact mem_insert_of_mem (q (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hje,(mem_sdiff.mp hj).1⟩,
          (mem_sdiff.mp hj).2⟩))
    · have need (S : Finset E) (hs : S ⊆ U) (hp : P S) : e ∈ S := by
        by_contra he; apply hkeep (monoP (subset_erase.mpr ⟨hs,he⟩) hp)
      obtain ⟨X,hX,hx,hp,q⟩ := iy (insert e L) U (insert_subset (need U Subset.rfl hU) hLU) hU
        (fun S hs hp ↦ insert_subset (need S hs hp) (forced S hs hp)) (by
          intro S hl hs
          have he : e ∈ S := hl (mem_insert_self ..)
          simpa [DecisionTree.eval, bits, he] using correct S ((subset_insert ..).trans hl) hs)
      refine ⟨X,(subset_insert ..).trans hX,hx,hp,?_⟩
      have he : e ∈ X := hX (mem_insert_self ..)
      simp only [DecisionTree.queried, bits, decide_eq_true_eq, he, ite_true]
      intro j hj; by_cases hje : j = e
      · exact mem_insert.mpr (.inl hje)
      · exact mem_insert_of_mem (q (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
          by simpa [hje] using (mem_sdiff.mp hj).2⟩))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Graph-connectivity predicate on unordered adjacency bits.**
One input bit is indexed by each edge of the complete simple graph on a finite vertex set $V$.
The answer is true precisely when the graph consisting of its present edges is connected.
There are no loop queries and the two orientations of a pair share one bit.

Source: Arora and Barak, 8 January 2007 draft, Example 11.3 and Theorem 11.4, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This uses one coordinate per unordered
pair in the book's adjacency-matrix query problem. -/
@[expose] noncomputable def connectedBit (x : (⊤ : SimpleGraph V).edgeSet → Bool) : Bool := by
  classical exact decide (fromEdgeSet (Subtype.val '' {e | x e = true})).Connected

private abbrev pairs (V : Type*) := ↥((⊤ : SimpleGraph V).edgeSet)

private def graph (S : Finset (pairs V)) : SimpleGraph V :=
  fromEdgeSet (Subtype.val '' (S : Set (pairs V)))

omit [Fintype V] [DecidableEq V] in
private theorem edge_mem (S : Finset (pairs V)) (e : pairs V) :
    e.val ∈ (graph S).edgeSet ↔ e ∈ S := by
  have hn := (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.property
  simp [graph, hn, Sym2.mem_diagSet]

omit [Fintype V] [DecidableEq V] in
private theorem graph_le {S T : Finset (pairs V)} : graph S ≤ graph T ↔ S ⊆ T := by
  rw [← edgeSet_subset_edgeSet]; constructor
  · intro h e he; exact (edge_mem T e).1 (h ((edge_mem S e).2 he))
  · intro h e he
    let a : pairs V := ⟨e, edgeSet_mono le_top he⟩
    exact (edge_mem T a).2 (h ((edge_mem S a).1 he))

private def mask (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (pairs V) :=
  univ.filter (fun e ↦ e.val ∈ G.edgeSet)

private theorem graph_mask (G : SimpleGraph V) [DecidableRel G.Adj] : graph (mask G) = G := by
  apply edgeSet_inj.mp; ext e
  by_cases he : e ∈ (⊤ : SimpleGraph V).edgeSet
  · exact (edge_mem _ ⟨e,he⟩).trans (by simp [mask])
  · exact iff_of_false (fun h ↦ he (edgeSet_mono le_top h)) (fun h ↦ he (edgeSet_mono le_top h))

omit [Fintype V] [DecidableEq V] in
private theorem basis_exists [Finite V] (U : Finset (pairs V)) (h : (graph U).Connected)
    (e : pairs V) (he : e ∈ U) : ∃ T ⊆ U, e ∈ T ∧ Minimal (fun S ↦ (graph S).Connected) T := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨z,hz⟩ := e
  induction z using Sym2.inductionOn with | _ a b =>
    have hadj := (edge_mem U ⟨s(a,b),hz⟩).2 he
    have hab : a ≠ b := (mem_edgeSet _).mp hadj |>.ne
    have hed : edge a b ≤ graph U := (edge_le_iff _).mpr (.inr hadj)
    have hacy : (edge a b).IsAcyclic := by
      simpa using (isAcyclic_bot (V := V)).sup_edge_of_not_reachable
        (show ¬(⊥ : SimpleGraph V).Reachable a b by simpa using hab)
    obtain ⟨T, ht, hu, hT⟩ := h.exists_isTree_le_of_le_of_isAcyclic hed hacy
    refine ⟨mask T, graph_le.mp (by simpa [graph_mask] using hu), ?_, ?_⟩
    · simpa [mask] using ((edge_le_iff _).mp ht).resolve_left hab
    · constructor
      · simpa [graph_mask] using hT.connected
      · intro S hs hst; apply graph_le.mp; rw [graph_mask]
        exact (isTree_iff_minimal_connected.mp hT).le_of_le hs
          (by simpa [graph_mask] using graph_le.mpr hst)

/-- **A connectivity decision tree has an input on which every pair is inspected.**
Let $T$ be a deterministic binary query tree computing connectivity for all simple graphs on
$n\ge1$ labelled vertices. There is a connected input on which the distinct queries include
the entire set of $\binom n2$ coordinates. Repeated inspections cannot shorten it.

Source: Arora and Barak, 8 January 2007 draft, Theorem 11.4, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the delete-unless-it-
disconnects adversary. Here a spanning-tree extension supplies the invariant for arbitrary
query orders and for queries repeated on a computation path. -/
theorem queries_every_pair [Nonempty V] (t : DecisionTree (⊤ : SimpleGraph V).edgeSet)
    (ht : t.Computes (connectedBit (V := V))) :
    ∃ x, connectedBit x = true ∧ t.queried x = univ := by
  classical
  let P := fun S : Finset (pairs V) ↦ (graph S).Connected
  have hu : P univ := by
    have he : mask (⊤ : SimpleGraph V) = univ := eq_univ_of_forall fun e ↦
      mem_filter.mpr ⟨mem_univ _, e.property⟩
    change (graph univ).Connected; rw [← he, graph_mask]; exact connected_top
  obtain ⟨X,_,_,hp,hq⟩ := adversary P (fun _ _ h hp ↦ Connected.mono (graph_le.mpr h) hp)
    basis_exists t ∅ univ (empty_subset _) hu (fun _ _ _ ↦ empty_subset _) (by
      intro S _ _; rw [ht]; simp [connectedBit, bits, P, graph])
  refine ⟨bits X, ?_, eq_univ_of_forall fun e ↦ hq ?_⟩
  · simpa [connectedBit, bits, P, graph] using hp
  · simp

omit [DecidableEq V] in
/-- **Exact deterministic query depth of undirected graph connectivity.**
Among binary decision trees computing connectivity on all simple graphs on $n\ge1$ labelled
vertices, the minimum worst-case depth is $\binom n2$. The lower bound counts distinct queries
along one actual input path; querying every unordered pair once attains the bound.

Source: Arora and Barak, 8 January 2007 draft, Theorem 11.4, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the exact decision-tree depth,
not the smaller input-dependent certificate size. -/
theorem exact_depth [Nonempty V] : decisionTreeDepth (connectedBit (V := V)) =
    (Fintype.card V).choose 2 := by
  classical
  have hc : Fintype.card (pairs V) = (Fintype.card V).choose 2 :=
    (edgeFinset_card (G := (⊤ : SimpleGraph V))).symm.trans card_edgeFinset_top_eq_card_choose_two
  refine le_antisymm ((decisionTreeDepth_le_card _).trans_eq hc) ?_
  obtain ⟨t,ht,hd⟩ := exists_tree_decisionTreeDepth (connectedBit (V := V))
  obtain ⟨x,_,hx⟩ := queries_every_pair (V := V) t ht
  have h := t.card_queried_le_depth x
  rwa [hx,card_univ,hc,hd] at h

end Cslib.QueryComplexity.ConnectivityAdversary
