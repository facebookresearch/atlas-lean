/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Induced width of a vertex ordering -/

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

variable {V : Type*} {n : ℕ}

/-- A fill step keeps all edges of the current graph and adds an edge between each pair
of distinct neighbours of `v` whose ranks under `order` are both lower than that of `v`. -/
def fillEarlierNeighbours (order : V ≃ Fin n) (G : SimpleGraph V) (v : V) : SimpleGraph V :=
  G ⊔ {
    Adj := fun x y => x ≠ y ∧ order x < order v ∧ order y < order v ∧ G.Adj v x ∧ G.Adj v y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

theorem fillEarlierNeighbours_adj (order : V ≃ Fin n) (G : SimpleGraph V) (v x y : V) :
    (fillEarlierNeighbours order G v).Adj x y ↔
      G.Adj x y ∨
        (x ≠ y ∧ order x < order v ∧ order y < order v ∧ G.Adj v x ∧ G.Adj v y) :=
  Iff.rfl

/-- The induced graph for ordering `order` fills from the highest rank to the lowest.
Each step uses the current graph, including fill edges already added, and never deletes edges.
Source: R. Dechter, *Bucket elimination: a unifying framework for reasoning*, §2.1. -/
def inducedGraph (order : V ≃ Fin n) (G : SimpleGraph V) : SimpleGraph V :=
  (List.finRange n).reverse.foldl (fun H i => fillEarlierNeighbours order H (order.symm i)) G

/-- All edges of the original graph are retained by the reverse fill process. -/
theorem le_inducedGraph (order : V ≃ Fin n) (G : SimpleGraph V) : G ≤ inducedGraph order G := by
  have h (ks : List (Fin n)) (H : SimpleGraph V) :
      H ≤ ks.foldl (fun J i => fillEarlierNeighbours order J (order.symm i)) H := by
    induction ks generalizing H with
    | nil => exact le_rfl
    | cons k ks ih =>
      exact le_trans le_sup_left (ih (fillEarlierNeighbours order H (order.symm k)))
  exact h _ G

/-- **Induced width of an ordering.** The maximum number of earlier neighbours of any vertex
in the induced graph. The maximum is zero on the empty vertex type. This definition concerns a
fixed ordering, not the minimum over orderings or its relation to tree-width.
Source: R. Dechter, *Bucket elimination: a unifying framework for reasoning*, §2.1. -/
noncomputable def inducedWidth [Fintype V] (order : V ≃ Fin n) (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.sup fun v =>
    (Finset.univ.filter fun u => order u < order v ∧ (inducedGraph order G).Adj v u).card

/-- **A fill step adds no edge exactly when the earlier neighbours form a clique.** The fill step
at `v` leaves `G` unchanged if and only if any two distinct neighbours of `v` whose ranks are
lower than that of `v` are already adjacent in `G`. -/
theorem fillEarlierNeighbours_eq_self_iff (order : V ≃ Fin n) (G : SimpleGraph V) (v : V) :
    fillEarlierNeighbours order G v = G ↔ G.IsClique {u | order u < order v ∧ G.Adj v u} :=
 by
  constructor
  · intro h x hx y hy hxy
    simp only [Set.mem_ofPred_eq] at hx hy
    have hmem : (fillEarlierNeighbours order G v).Adj x y := by
      rw [fillEarlierNeighbours_adj]
      exact Or.inr ⟨hxy, hx.1, hy.1, hx.2, hy.2⟩
    rw [h] at hmem
    exact hmem
  · intro h
    refine le_antisymm ?_ le_sup_left
    intro x y hxy
    rw [fillEarlierNeighbours_adj] at hxy
    rcases hxy with hxy | ⟨hxy, hxv, hyv, hvx, hvy⟩
    · exact hxy
    · refine h ?_ ?_ hxy
      · exact ⟨hxv, hvx⟩
      · exact ⟨hyv, hvy⟩

private theorem iw_p_foldl_eq_self {V : Type*} {n : ℕ} (order : V ≃ Fin n)
    (G : SimpleGraph V) (h : ∀ v, G.IsClique {u | order u < order v ∧ G.Adj v u})
    (l : List (Fin n)) :
    l.foldl (fun H i => fillEarlierNeighbours order H (order.symm i)) G = G := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hstep : fillEarlierNeighbours order G (order.symm a) = G :=
      (fillEarlierNeighbours_eq_self_iff order G _).mpr (h _)
    simp only [List.foldl_cons, hstep, ih]

/-- **No fill edges.** If, for every vertex, its neighbours of lower rank are pairwise adjacent,
then the reverse fill process adds no edge and the induced graph is the graph itself.
Source: R. Dechter, *Bucket elimination: a unifying framework for reasoning*, §4.2, Example 2:
the ordered graph and its induced graph coincide when all earlier neighbours of each node are
already connected. -/
theorem inducedGraph_eq_self (order : V ≃ Fin n) (G : SimpleGraph V)
    (h : ∀ v, G.IsClique {u | order u < order v ∧ G.Adj v u}) : inducedGraph order G = G :=
 by
  unfold inducedGraph
  exact iw_p_foldl_eq_self order G h _

private theorem iw_p_pathGraph_earlier {n : ℕ} (v x : Fin n)
    (hlt : x < v) (hadj : (pathGraph n).Adj v x) : x.val + 1 = v.val := by
  rw [pathGraph_adj] at hadj
  rcases hadj with h | h
  · omega
  · exact h

/-- **The path needs no fill edges in its natural order.** Ordered along the path, each vertex of
`pathGraph n` has at most one neighbour of lower rank, so the induced graph is the path itself. -/
theorem inducedGraph_pathGraph :
    inducedGraph (Equiv.refl (Fin n)) (pathGraph n) = pathGraph n :=
 by
  apply inducedGraph_eq_self
  intro v x hx y hy hne
  simp only [Set.mem_ofPred_eq, Equiv.refl_apply] at hx hy
  obtain ⟨hxlt, hxadj⟩ := hx
  obtain ⟨hylt, hyadj⟩ := hy
  have hxval : x.val + 1 = v.val := iw_p_pathGraph_earlier v x hxlt hxadj
  have hyval : y.val + 1 = v.val := iw_p_pathGraph_earlier v y hylt hyadj
  have hxy : x = y := by
    rw [Fin.ext_iff]
    omega
  exact absurd hxy hne

private theorem iw_p_mem_filter {α : Type*} (p : α → Prop) (d : DecidablePred p)
    (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p d s a

/-- **A chain has induced width one.** The path on `n ≥ 2` vertices, ordered along the path, has
induced width `1`. Source: R. Dechter, *Bucket elimination: a unifying framework for reasoning*,
§2.1: a tree ordered so that each node follows its parent (Fig. 6) has width and induced width
`1`; a chain is such a tree. -/
theorem inducedWidth_pathGraph (hn : 2 ≤ n) :
    inducedWidth (Equiv.refl (Fin n)) (pathGraph n) = 1 :=
 by
  unfold inducedWidth
  rw [inducedGraph_pathGraph]
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    simp only [Finset.card_le_one]
    intro a ha b hb
    have ha2 := (iw_p_mem_filter _ _ _ _).mp ha
    have hb2 := (iw_p_mem_filter _ _ _ _).mp hb
    simp only [Finset.mem_univ, true_and, Equiv.refl_apply] at ha2 hb2
    obtain ⟨halt, hadj⟩ := ha2
    obtain ⟨hblt, hbdj⟩ := hb2
    have hava : a.val + 1 = v.val := iw_p_pathGraph_earlier v a halt hadj
    have hvb : b.val + 1 = v.val := iw_p_pathGraph_earlier v b hblt hbdj
    rw [Fin.ext_iff]
    omega
  · have h1 : 1 < n := by omega
    have h0 : 0 < n := by omega
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (⟨1, h1⟩ : Fin n)))
    simp only [Finset.one_le_card]
    refine ⟨⟨0, h0⟩, ?_⟩
    apply (iw_p_mem_filter _ _ _ _).mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [Equiv.refl_apply, Fin.mk_lt_mk]
      omega
    · rw [pathGraph_adj]
      exact Or.inr rfl

/-- A path on at most one vertex has no edges, so its induced width is `0`. -/
theorem inducedWidth_pathGraph_of_le_one (hn : n ≤ 1) :
    inducedWidth (Equiv.refl (Fin n)) (pathGraph n) = 0 :=
 by
  unfold inducedWidth
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    simp only [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hu2 := (iw_p_mem_filter _ _ _ _).mp hu
    simp only [Finset.mem_univ, true_and, Equiv.refl_apply] at hu2
    obtain ⟨hlt, -⟩ := hu2
    have hv := v.isLt
    have hu := u.isLt
    omega
  · exact Nat.zero_le _

end SimpleGraph
