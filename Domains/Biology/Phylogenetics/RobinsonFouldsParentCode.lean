/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsEdgeMasks
public import Domains.Biology.Phylogenetics.RobinsonFouldsTreeWitness

/-!
# Edge-list trees constructed by descending parents

Listing one edge to a lower-numbered parent for every nonroot vertex produces
an input tree in the original RF encoding. The side of a parent edge away from
the root is exactly the descendants of the child. This connects a finite
rooted construction to the existing unrooted split-distance definition.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function

-- List each nonroot vertex's edge to its parent, in increasing vertex order.
def parentEdges {n : ℕ} (root : Fin n) (parent : Fin n → Fin n) : List (ℕ × ℕ) :=
  ((List.finRange n).filter fun v => decide (v ≠ root)).map fun v => (v.val, (parent v).val)

/-- **Turn a parent table into the explicit original tree code.**
Construct the original, explicit `TreeCode` from a parent table and vertex labels.

Source: introduced here. -/
abbrev parentTreeCode (labels : List ℕ) (root : Fin labels.length)
    (parent : Fin labels.length → Fin labels.length) : TreeCode :=
  (labels, parentEdges root parent)

private theorem parentEdges_members {n : ℕ} (root : Fin n) (parent : Fin n → Fin n)
    (edge : ℕ × ℕ) : edge ∈ parentEdges root parent ↔
      ∃ v : Fin n, v ≠ root ∧ (v.val, (parent v).val) = edge := by
  simp [parentEdges, List.mem_map]

private theorem parentEdges_members_fin {n : ℕ} {root : Fin n} {parent : Fin n → Fin n}
    (u v : Fin n) : (u.val, v.val) ∈ parentEdges root parent ↔
      u ≠ root ∧ parent u = v := by
  rw [parentEdges_members]
  constructor
  · rintro ⟨w, hwr, he⟩
    have hwu : w = u := Fin.ext (congrArg Prod.fst he)
    subst w
    exact ⟨hwr, Fin.ext (congrArg Prod.snd he)⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- **Adjacency in a descending-parent code.**
Adjacency in a descending-parent code is exactly adjacency along a parent edge.

Source: derived here. -/
theorem parentTreeCode_adj_iff {labels : List ℕ} {root : Fin labels.length}
    {parent : Fin labels.length → Fin labels.length}
    (lower : ∀ u, u ≠ root → (parent u).val < u.val) (u v : Fin labels.length) :
    (graph (parentTreeCode labels root parent)).Adj u v ↔
      (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u) := by
  change (SimpleGraph.fromRel (fun a b : Fin labels.length =>
    (a.val, b.val) ∈ parentEdges root parent)).Adj u v ↔ _
  rw [SimpleGraph.fromRel_adj]
  rw [parentEdges_members_fin, parentEdges_members_fin]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨hn, he⟩ | ⟨hn, he⟩
  · exact (lower _ hn).ne (congrArg Fin.val he)
  · exact (lower _ hn).ne (congrArg Fin.val he)

private theorem nonroot_card_succ {n : ℕ} (root : Fin n) :
    Fintype.card {u : Fin n // u ≠ root} + 1 = n := by
  classical
  let s : Finset (Fin n) := Finset.univ.erase root
  let e : {u : Fin n // u ≠ root} ≃ s := Equiv.subtypeEquivRight (fun u => by simp [s])
  have he := Fintype.card_congr e
  rw [Fintype.card_coe] at he
  rw [he]
  simpa [s] using Finset.card_erase_add_one (Finset.mem_univ root)

private theorem parentCode_edge_card {labels : List ℕ} {root : Fin labels.length}
    {parent : Fin labels.length → Fin labels.length}
    (lower : ∀ u, u ≠ root → (parent u).val < u.val) :
    (graph (parentTreeCode labels root parent)).edgeFinset.card + 1 = labels.length := by
  classical
  let G : SimpleGraph (Fin labels.length) := graph (parentTreeCode labels root parent)
  let f (u : {u : Fin labels.length // u ≠ root}) : G.edgeSet :=
    ⟨s(u.1, parent u.1), by
      change G.Adj u.1 (parent u.1)
      exact (parentTreeCode_adj_iff lower _ _).mpr (Or.inl ⟨u.2, rfl⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      have he : s(u.1, parent u.1) = s(v.1, parent v.1) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp he with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
      · exact Subtype.ext h₁
      · have hlu := lower u.1 u.2
        have hlv := lower v.1 v.2
        rw [h₂] at hlu
        rw [← h₁] at hlv
        exact (lt_asymm hlu hlv).elim
    · rintro ⟨e, he⟩
      obtain ⟨u, v⟩ := e
      change G.Adj u v at he
      have ha := (parentTreeCode_adj_iff lower u v).mp he
      rcases ha with ⟨hu, huv⟩ | ⟨hv, hvu⟩
      · refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
        change s(u, parent u) = s(u, v)
        rw [huv]
      · refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
        change s(v, parent v) = s(u, v)
        rw [hvu, Sym2.eq_swap]
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  change Nat.card G.edgeSet + 1 = _
  rw [← hc, Nat.card_eq_fintype_card]
  exact nonroot_card_succ root

/-- **Descending-parent codes give well-formed explicit trees.**
Every descending-parent code is a well-formed unrooted tree, with exactly one copy
of each edge in the written list.

Source: derived here. -/
theorem parentTreeCode_wellFormed {labels : List ℕ} {root : Fin labels.length}
    {parent : Fin labels.length → Fin labels.length}
    (lower : ∀ u, u ≠ root → (parent u).val < u.val) :
    WellFormed (parentTreeCode labels root parent) := by
  constructor
  · exact ((List.nodup_finRange _).filter _).map
      (fun _ _ h => Fin.ext (congrArg Prod.fst h))
  constructor
  · intro e he
    obtain ⟨u, hu, rfl⟩ := (parentEdges_members root parent e).mp he
    refine ⟨u.isLt, (parent u).isLt, (lower u hu).ne', ?_⟩
    intro hr
    obtain ⟨hv, hp⟩ := (parentEdges_members_fin (parent u) u).mp hr
    have hlow := lower _ hv
    rw [hp] at hlow
    exact lt_asymm hlow (lower u hu)
  · apply (IsTreeShape.isTree (root := root) (depth := fun u => u.val) (parent := parent))
    exact ⟨fun u => u.isLt,
      fun u hu => ⟨(parentTreeCode_adj_iff lower u (parent u)).mpr (Or.inl ⟨hu, rfl⟩),
        lower u hu⟩, parentCode_edge_card lower⟩

-- Vertices whose iterated parent chain reaches `child`.
def parentDescendants {V : Type*} (parent : V → V) (child : V) : Set V :=
  {v | ∃ k : ℕ, parent^[k] v = child}

private theorem descend_parent_iff {V : Type*} (parent : V → V) {child v : V} (h : v ≠ child) :
    v ∈ parentDescendants parent child ↔ parent v ∈ parentDescendants parent child := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact (h hk).elim
    | succ k => exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩

/-- **Removing a parent edge cuts off precisely the descendants.**
An edge to a child cuts off exactly that child's descendants.

Source: derived here. -/
theorem parentTreeCode_edgeSide {labels : List ℕ} {root : Fin labels.length}
    {parent : Fin labels.length → Fin labels.length} (at_root : parent root = root)
    (lower : ∀ u, u ≠ root → (parent u).val < u.val)
    {child : Fin labels.length} (hc : child ≠ root) :
    EdgeSide (graph (parentTreeCode labels root parent)) (parent child) child
      (parentDescendants parent child) := by
  have hle (v : Fin labels.length) : (parent v).val ≤ v.val := by
    by_cases h : v = root
    · subst v
      rw [at_root]
    · exact (lower v h).le
  have hiter (n : ℕ) (v : Fin labels.length) : ((parent^[n]) v).val ≤ v.val := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hle _).trans ih
  refine ⟨?_, ⟨0, rfl⟩, ?_⟩
  · rintro ⟨k, hk⟩
    have hb := hiter k (parent child)
    have hkv := congrArg (fun v : Fin labels.length => v.val) hk
    exact (lower child hc).not_ge (hkv ▸ hb)
  intro u v hadj hne
  rcases (parentTreeCode_adj_iff lower u v).mp hadj with ⟨_, huv⟩ | ⟨_, hvu⟩
  · have hnc : u ≠ child := by
      intro hu
      apply hne
      calc
        s(u, v) = s(u, parent u) := congrArg (fun x : Fin labels.length => s(u, x)) huv.symm
        _ = s(child, parent child) := by rw [hu]
        _ = s(parent child, child) := Sym2.eq_swap
    simpa only [huv] using descend_parent_iff parent hnc
  · have hnc : v ≠ child := by
      intro hv
      apply hne
      calc
        s(u, v) = s(parent v, v) := congrArg (fun x : Fin labels.length => s(x, v)) hvu.symm
        _ = s(parent child, child) := by rw [hv]
    simpa only [hvu] using (descend_parent_iff parent hnc).symm

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
