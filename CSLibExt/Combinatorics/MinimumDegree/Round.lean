/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Matching.EndpointDeletion

/-!
# One round of minimum-degree selection

On a finite vertex type, select a vertex of least positive residual arc degree and any
of its current neighbors. Delete all edges at both endpoints before the next pick. A bidirected
edge contributes two to the arc degree, as in Ay, Dang and Kahveci (2012), *Metabolic network
alignment in large scale by network compression*, Methods, “Minimum degree selection”.
-/

@[expose] public section

namespace Cslib.Combinatorics.MinimumDegree

open SimpleGraph MathlibExt.Combinatorics.Matching

variable {V : Type*} {D G : SimpleGraph V} {a b : V}

/-- On a finite vertex type, the residual in-degree plus out-degree: each neighbor contributes
once, with one extra for a bidirected edge. Take `D = ⊥` for ordinary simple degree. In general
this is a sum of `Set.ncard`s, each of which is zero on an infinite set. -/
noncomputable def arcDegree (D G : SimpleGraph V) (x : V) : ℕ :=
  (G.neighborSet x).ncard + ((G ⊓ D).neighborSet x).ncard

/-- A completed round on `G`. While an edge remains, choose a vertex `a` of least positive
`arcDegree D` in the current graph and any current neighbor `b`. Delete all edges incident to
`a` or `b` before the next pick. Ties are unrestricted. Each pick requires a finite vertex type;
the round stops exactly when the graph has no edges. -/
inductive Round (D : SimpleGraph V) : SimpleGraph V → Type _ where
  | done {G : SimpleGraph V} (terminal : G = ⊥) : Round D G
  | pick [finite : Finite V] {G : SimpleGraph V} {a b : V} (edge : G.Adj a b)
      (least : ∀ x, (G.neighborSet x).Nonempty → arcDegree D G a ≤ arcDegree D G x)
      (rest : Round D (afterPair G a b)) : Round D G

namespace Round

/-- Subgraph of precisely the edges taken by this round. -/
def selected : {G : SimpleGraph V} → Round D G → G.Subgraph
  | _, .done _ => ⊥
  | _, .pick (finite := _) edge _ rest => putPair edge rest.selected

/-- Number of picks (merges) in the round. -/
def merges : {G : SimpleGraph V} → Round D G → ℕ
  | _, .done _ => 0
  | _, .pick (finite := _) _ _ rest => rest.merges + 1

/-- Number of picks at which no vertex of the current residual graph has `arcDegree D` one.
A vertex joined to its sole neighbor in both directions has arc degree two, not one. -/
noncomputable def noLeaf : {G : SimpleGraph V} → Round D G → ℕ
  | _, .done _ => 0
  | G, .pick (finite := _) (a := a) _ _ rest => rest.noLeaf + if arcDegree D G a = 1 then 0 else 1

theorem isMatching (r : Round D G) : r.selected.IsMatching := by
  induction r with
  | done h => subst_vars; exact fun _ h => False.elim h
  | pick h _ _ ih => exact putPair_isMatching h ih

theorem ncard_selected [Finite V] (r : Round D G) : r.selected.edgeSet.ncard = r.merges := by
  induction r with
  | done h => subst_vars; simp [selected, merges]
  | pick _ _ _ ih => simp [selected, merges, ncard_putPair, ih]

/-- Every edge has a selected endpoint, including edges skipped when their first
endpoint was matched to a different neighbor. -/
theorem covers (r : Round D G) {x y : V} (hxy : G.Adj x y) :
    x ∈ r.selected.verts ∨ y ∈ r.selected.verts := by
  induction r with
  | done h => subst_vars; exact hxy.elim
  | @pick _ H a b h _ rest ih =>
    have ha : a ∈ (putPair h rest.selected).verts :=
      (putPair_adj h rest.selected).2 (.inl rfl) |>.fst_mem
    have hb : b ∈ (putPair h rest.selected).verts :=
      (putPair_adj h rest.selected).2 (.inl rfl) |>.snd_mem
    by_cases hres : (afterPair H a b).Adj x y
    · have lift {v : V} (hv : v ∈ rest.selected.verts) : v ∈ (putPair h rest.selected).verts := by
        obtain ⟨w, hw, _⟩ := rest.isMatching hv
        exact ((putPair_adj h rest.selected).2 (.inr hw)).fst_mem
      exact (ih hres).imp lift lift
    · rw [afterPair_adj] at hres
      change x ∈ (putPair h rest.selected).verts ∨ y ∈ (putPair h rest.selected).verts
      grind

/-- The edges selected by a completed round form an inclusion-maximal matching of the input
graph: no strictly larger matching contains it. Its cardinality need not be maximum. -/
theorem maximal (r : Round D G) : Maximal Subgraph.IsMatching r.selected := by
  refine ⟨r.isMatching, fun N hN hle => ?_⟩
  suffices N.edgeSet = r.selected.edgeSet from
    (Subgraph.IsMatching.injOn_edgeSet hN r.isMatching this).le
  apply Set.Subset.antisymm _ (Subgraph.edgeSet_mono hle)
  rintro ⟨x, y⟩ he
  have hxy : N.Adj x y := he
  rcases r.covers (N.adj_sub hxy) with hx | hy
  · obtain ⟨z, hz, _⟩ := r.isMatching hx
    exact hN.eq_of_adj_left (hle.2 hz) hxy ▸ hz
  · obtain ⟨z, hz, _⟩ := r.isMatching hy
    exact hN.eq_of_adj_left (hle.2 hz) (N.adj_symm hxy) ▸ r.selected.adj_symm hz

theorem noLeaf_le_merges (r : Round D G) : r.noLeaf ≤ r.merges := by
  induction r with
  | done h => subst_vars; exact le_rfl
  | pick _ _ _ ih => simp only [noLeaf, merges]; split <;> omega

/-- In a finite graph, if `a` is incident to an edge and minimizes `arcDegree D` over vertices
with neighbors, it has arc degree one exactly when some vertex has arc degree one. -/
theorem least_eq_one_iff [Finite V] (edge : G.Adj a b)
    (least : ∀ x, (G.neighborSet x).Nonempty → arcDegree D G a ≤ arcDegree D G x) :
    arcDegree D G a = 1 ↔ ∃ x, arcDegree D G x = 1 := by
  refine ⟨fun h => ⟨a, h⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hpos : 0 < (G.neighborSet a).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, edge⟩
  have hx' : (G.neighborSet x).Nonempty := by
    by_contra! he
    have he' : (G ⊓ D).neighborSet x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun y hy => he.subset (show G.Adj x y from hy.1))
    simp [arcDegree, he, he'] at hx
  have hle := (least x hx').trans_eq hx
  unfold arcDegree at hle ⊢
  omega

/-- For a legal pick on a finite graph, `noLeaf` equals the residual round’s count plus zero
if any vertex of the current graph has `arcDegree D` one, and plus one otherwise. -/
theorem noLeaf_pick [Finite V] (edge : G.Adj a b)
    (least : ∀ x, (G.neighborSet x).Nonempty → arcDegree D G a ≤ arcDegree D G x)
    (rest : Round D (afterPair G a b)) :
    (pick edge least rest).noLeaf = rest.noLeaf +
      (open Classical in if ∃ x, arcDegree D G x = 1 then 0 else 1) := by
  classical
  simp only [noLeaf, least_eq_one_iff edge least]

/-- For a completed round on a finite graph `G`, its matching number is at most
`min (2 * r.merges) (r.merges + r.noLeaf)`: twice the number of picks, or the number of picks
plus those made when no vertex had arc degree one, whichever is smaller. Both matchings are on
the same input graph (Ay–Dang–Kahveci, Theorem 1 for one level). -/
theorem opt_le [Finite V] (r : Round D G) :
    matchingNum G ≤ min (2 * r.merges) (r.merges + r.noLeaf) := by
  have hadd : matchingNum G ≤ r.merges + r.noLeaf := by
    induction r with
    | done h =>
      subst_vars
      obtain ⟨M, hM⟩ := exists_maximum_matching (⊥ : SimpleGraph V)
      rw [← hM.ncard_eq_matchingNum]
      have he : M.edgeSet = ∅ := Set.eq_empty_of_subset_empty (by simpa using M.edgeSet_subset)
      simp [he, merges, noLeaf]
    | @pick _ H a b h _ rest ih =>
      simp only [merges, noLeaf]
      split
      next hd =>
        have hsub : (H.neighborSet a).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by
          unfold arcDegree at hd
          omega)
        rw [matchingNum_eq_afterPair_add_one h (fun _ hx => hsub hx h)]
        omega
      next => have := matchingNum_le_afterPair_add_two H a b; omega
  have := r.noLeaf_le_merges
  omega

/-- For finite vertex and label types, a surjective relabeling that identifies distinct
vertices exactly when their edge was selected has one fewer label per pick: the original
vertex count is the label count plus the number of picks. -/
theorem card_eq_card_add_merges [Finite V] (r : Round D G) {W : Type*} [Finite W]
    (q : V → W) (onto : Function.Surjective q)
    (pairs : ∀ x y, q x = q y ↔ x = y ∨ r.selected.Adj x y) :
    Nat.card V = Nat.card W + r.merges := by
  classical
  induction r generalizing W with
  | done h =>
    have inj : Function.Injective q := fun {x y} h => ((pairs x y).1 h).resolve_right
      (fun e => Subgraph.not_bot_adj e)
    simpa [merges] using Nat.card_congr (Equiv.ofBijective q ⟨inj, onto⟩)
  | @pick _ H a b edge least rest ih =>
    have hp (x y : V) : q x = q y ↔ x = y ∨ s(a,b) = s(x,y) ∨ rest.selected.Adj x y := by
      rw [pairs]; simp only [selected, putPair_adj]
    have qab := (hp a b).2 (.inr (.inl rfl))
    -- Split this pair again: `b` receives a fresh label and `a` retains their old label.
    let splitLabel (x : V) : Option W := if x = b then none else some (q x)
    have sur : Function.Surjective splitLabel := by
      rintro (_ | w)
      · exact ⟨b, by simp [splitLabel]⟩
      obtain ⟨x, rfl⟩ := onto w
      by_cases hx : x = b
      · subst x; exact ⟨a, by simp [splitLabel, edge.ne, qab]⟩
      · exact ⟨x, by simp [splitLabel, hx]⟩
    have inv (x y : V) : splitLabel x = splitLabel y ↔ x = y ∨ rest.selected.Adj x y := by
      by_cases hx : x = b <;> by_cases hy : y = b
      · subst_vars; simp
      · subst x
        have hn : ¬rest.selected.Adj b y := fun h =>
          (afterPair_adj.mp (rest.selected.adj_sub h)).2.2.2.1 rfl
        simpa [splitLabel, Ne.symm hy, hy] using hn
      · subst y
        have hn : ¬rest.selected.Adj x b := fun h =>
          (afterPair_adj.mp (rest.selected.adj_sub h)).2.2.2.2 rfl
        simpa [splitLabel, hx] using hn
      · simp [splitLabel, hx, hy, hp, Ne.symm hx, Ne.symm hy]
    have hc := ih splitLabel sur inv
    let := Fintype.ofFinite W
    simpa [Nat.card_eq_fintype_card (α := Option W), Nat.card_eq_fintype_card (α := W), merges,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

/-- If every pick of a round on a finite graph was made with an arc-degree-one vertex
available, the selected matching has maximum cardinality. -/
theorem maximum_of_noLeaf_eq_zero [Finite V] (r : Round D G) (h : r.noLeaf = 0) :
    IsMaximumMatching G r.selected := by
  refine ⟨r.isMatching, fun M hM => (ncard_le_matchingNum hM).trans ?_⟩
  rw [r.ncard_selected]
  simpa [h] using r.opt_le.trans (min_le_right _ _)

/-- Every finite input admits a complete sequence of choices, even when it has isolated vertices. -/
theorem exists_round [Finite V] (D G : SimpleGraph V) : Nonempty (Round D G) := by
  classical
  let := Fintype.ofFinite V
  by_cases h : G = ⊥
  · exact ⟨done h⟩
  obtain ⟨u, v, huv⟩ := G.ne_bot_iff_exists_adj.mp h
  let S := Finset.univ.filter fun x => (G.neighborSet x).Nonempty
  have hS (x : V) : x ∈ S ↔ (G.neighborSet x).Nonempty := by simp [S]
  obtain ⟨a, ha, hleast⟩ := S.exists_min_image (arcDegree D G) ⟨u, (hS u).2 ⟨v, huv⟩⟩
  obtain ⟨b, hab⟩ := (hS a).1 ha
  have hlt : (afterPair G a b).edgeSet.ncard < G.edgeSet.ncard := by
    apply Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr (lt_of_le_not_ge (G.deleteEdges_le _) ?_))
    intro H
    exact (afterPair_adj.mp (H hab)).2.1 rfl
  obtain ⟨rest⟩ := exists_round D (afterPair G a b)
  exact ⟨pick hab (fun x hx => hleast x ((hS x).2 hx)) rest⟩
termination_by G.edgeSet.ncard

end Round
end Cslib.Combinatorics.MinimumDegree
