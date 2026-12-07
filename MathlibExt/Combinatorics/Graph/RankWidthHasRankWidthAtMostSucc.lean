/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RankWidth
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition


/-!
# Rank-width and tree-width

A finite graph of tree-width at most `k` has rank-width at most `k + 1`.
Choose a bag containing each vertex and recursively partition the decomposition tree
into branches. Merge these groups into a binary tree; every cut is separated by one bag.
Factoring its cut matrix through that bag bounds its rank by the bag's cardinality.
Suppressing the binary tree's root yields the required rank-decomposition.

## References

* S. Oum, *Rank-width is less than or equal to branch-width*, J. Graph Theory 57 (2008)
  239–244, source of the theorem and separator argument.
* S. Oum, *Rank-width: algorithmic and structural results*, Discrete Appl. Math. 231 (2017)
  15–24, arXiv:1601.03800v2, Section 4.2.
-/

@[expose] public section

namespace SimpleGraph.HasTreewidthAtMost

private def glue {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B) :
    SimpleGraph (A ⊕ B) := (G ⊕g H) ⊔ edge (.inl a) (.inr b)

private theorem glue_isTree {A B : Type} [Finite A] [Finite B]
    {G : SimpleGraph A} {H : SimpleGraph B} (a : A) (b : B)
    (hG : G.IsTree) (hH : H.IsTree) : (glue G H a b).IsTree := by
  classical
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hG.connected.sum_sup_edge hH.connected, ?_⟩
  have hcard : Nat.card (G ⊕g H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet := by
    rw [Nat.card_congr (edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum]
  have he : (glue G H a b).edgeSet = insert s(.inl a, .inr b) (G ⊕g H).edgeSet := by
    rw [glue, edgeSet_sup, edgeSet_edge]
    have hd : ¬s(Sum.inl a, Sum.inr b).IsDiag := by simp
    have hs : ({s(Sum.inl a, Sum.inr b)} : Set (Sym2 (A ⊕ B))) \ Sym2.diagSet =
        {s(Sum.inl a, Sum.inr b)} := by
      ext e
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨And.left, fun h => ⟨h, h ▸ hd⟩⟩
    rw [hs]
    exact Set.union_singleton
  have hn : s(.inl a, .inr b) ∉ (G ⊕g H).edgeSet := by simp
  rw [Nat.card_coe_set_eq, he, Set.ncard_insert_of_notMem hn,
    ← Nat.card_coe_set_eq]
  rw [hcard, Nat.card_sum]
  have h₁ := hG.ncard_edgeSet_add_one
  have h₂ := hH.ncard_edgeSet_add_one
  rw [← Nat.card_coe_set_eq] at h₁ h₂
  omega

open scoped Classical in
private theorem neighbor_glue_inl {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B)
    (a x : A) (b : B) : (glue G H a b).neighborSet (.inl x) =
      Sum.inl '' G.neighborSet x ∪ if x = a then {Sum.inr b} else ∅ := by
  classical
  ext y
  cases y <;> simp [glue, neighborSet, edge_adj, eq_comm]

open scoped Classical in
private theorem neighbor_glue_inr {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B)
    (a : A) (b y : B) : (glue G H a b).neighborSet (.inr y) =
      Sum.inr '' H.neighborSet y ∪ if y = b then {Sum.inl a} else ∅ := by
  classical
  ext x
  cases x <;> simp [glue, neighborSet, edge_adj, eq_comm]

/-- For a finite type `α`, an injective `f : α → β`, a point `c` outside the range of `f` and a
decidable proposition `p`, adding `c` to `f '' s` exactly when `p` holds gives `s.ncard + 1`
elements if `p` holds and `s.ncard` elements otherwise. -/
private theorem ncard_image_union_ite {α β : Type*} [Finite α] {f : α → β}
    (hf : Function.Injective f) (s : Set α) (c : β) (hc : c ∉ Set.range f) (p : Prop)
    [Decidable p] : (f '' s ∪ if p then {c} else ∅).ncard = s.ncard + if p then 1 else 0 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h, Set.union_singleton,
      Set.ncard_insert_of_notMem (fun hmem => hc (Set.image_subset_range f s hmem))
        ((Set.toFinite s).image f),
      Set.ncard_image_of_injective s hf]
  · simp [h, Set.ncard_image_of_injective _ hf]

open scoped Classical in
private theorem ncard_neighbor_glue_inl {A B : Type} [Finite A] [Finite B]
    (G : SimpleGraph A) (H : SimpleGraph B) (a x : A) (b : B) :
    ((glue G H a b).neighborSet (.inl x)).ncard =
      (G.neighborSet x).ncard + if x = a then 1 else 0 := by
  classical
  rw [neighbor_glue_inl]
  exact ncard_image_union_ite Sum.inl_injective (G.neighborSet x) (Sum.inr b) (by simp) (x = a)

open scoped Classical in
private theorem ncard_neighbor_glue_inr {A B : Type} [Finite A] [Finite B]
    (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b y : B) :
    ((glue G H a b).neighborSet (.inr y)).ncard =
      (H.neighborSet y).ncard + if y = b then 1 else 0 := by
  classical
  rw [neighbor_glue_inr]
  exact ncard_image_union_ite Sum.inr_injective (H.neighborSet y) (Sum.inl a) (by simp) (y = b)

private abbrev Shape := BinaryTree Unit

@[match_pattern] private abbrev Shape.tip : Shape := .nil
@[match_pattern] private abbrev Shape.fork (a b : Shape) : Shape := .node () a b
@[reducible] private def Nodes : Shape → Type
  | .tip => PUnit
  | .fork a b => (PUnit ⊕ Nodes a) ⊕ Nodes b

@[reducible] private def Leaves : Shape → Type
  | .tip => PUnit
  | .fork a b => Leaves a ⊕ Leaves b

@[instance_reducible] private noncomputable def nodesFintype (t : Shape) : Fintype (Nodes t) := by
  induction t using BinaryTree.unitRecOn with
  | base => exact inferInstanceAs (Fintype PUnit)
  | ind a b ia ib =>
    let _ := ia
    let _ := ib
    exact inferInstanceAs (Fintype ((PUnit ⊕ Nodes a) ⊕ Nodes b))

attribute [local instance] nodesFintype

private def root : (t : Shape) → Nodes t
  | .tip => PUnit.unit
  | .fork _ _ => .inl (.inl PUnit.unit)

private def leaf : (t : Shape) → Leaves t → Nodes t
  | .tip, x => x
  | .fork a _, .inl x => .inl (.inr (leaf a x))
  | .fork _ b, .inr x => .inr (leaf b x)

private def tree : (t : Shape) → SimpleGraph (Nodes t)
  | .tip => ⊥
  | .fork a b => glue (glue ⊥ (tree a) PUnit.unit (root a)) (tree b)
      (.inl PUnit.unit) (root b)

private theorem tree_isTree (t : Shape) : (tree t).IsTree := by
  induction t using BinaryTree.unitRecOn with
  | base => exact (IsTree.of_subsingleton : (⊥ : SimpleGraph PUnit).IsTree)
  | ind a b ia ib =>
    exact glue_isTree _ _ (glue_isTree _ _ IsTree.of_subsingleton ia) ib

private theorem leaf_injective (t : Shape) : Function.Injective (leaf t) := by
  induction t using BinaryTree.unitRecOn with
  | base => exact fun _ _ h => h
  | ind a b ia ib =>
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (ia (Sum.inr.inj (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (ib (Sum.inr.inj h))

open scoped Classical in
private noncomputable def degree (t : Shape) (x : Nodes t) : ℕ :=
  ((tree t).neighborSet x).ncard + if x = root t then 1 else 0

private theorem degree_tip (x : Nodes .tip) : degree .tip x = 1 := by
  cases x
  simp [degree, tree, root]

private theorem degree_fork_root (a b : Shape) : degree (.fork a b) (root (.fork a b)) = 3 := by
  simp [degree, tree, root, ncard_neighbor_glue_inl]

private theorem degree_fork_left (a b : Shape) (x : Nodes a) :
    degree (.fork a b) (.inl (.inr x)) = degree a x := by
  simp [degree, tree, root, ncard_neighbor_glue_inl, ncard_neighbor_glue_inr]
  rfl

private theorem degree_fork_right (a b : Shape) (x : Nodes b) :
    degree (.fork a b) (.inr x) = degree b x := by
  simp [degree, tree, root, ncard_neighbor_glue_inr]
  rfl

private theorem degree_one_or_three (t : Shape) (x : Nodes t) :
    degree t x = 1 ∨ degree t x = 3 := by
  induction t using BinaryTree.unitRecOn with
  | base => exact Or.inl (degree_tip x)
  | ind a b ia ib =>
    rcases x with (u | x) | x
    · cases u
      exact Or.inr (degree_fork_root a b)
    · rw [degree_fork_left]
      exact ia x
    · rw [degree_fork_right]
      exact ib x

private theorem range_leaf (t : Shape) (x : Nodes t) :
    x ∈ Set.range (leaf t) ↔ degree t x = 1 := by
  induction t using BinaryTree.unitRecOn with
  | base => exact ⟨fun _ => degree_tip x, fun _ => ⟨x, rfl⟩⟩
  | ind a b ia ib =>
    rcases x with (u | x) | x
    · cases u
      change _ ↔ degree (.fork a b) (root (.fork a b)) = 1
      rw [degree_fork_root]
      constructor
      · rintro ⟨y, hy⟩
        cases y <;> cases hy
      · intro h
        omega
    · rw [degree_fork_left, ← ia]
      simp [leaf]
    · rw [degree_fork_right, ← ib]
      simp [leaf]

private def part : (t : Shape) → Nodes t → Set (Leaves t)
  | .tip, _ => Set.univ
  | .fork _ _, .inl (.inl _) => Set.univ
  | .fork a _, .inl (.inr x) => Sum.inl '' part a x
  | .fork _ b, .inr x => Sum.inr '' part b x


private def Boundary {A : Type*} (G : SimpleGraph A) (S : Set A) (i j : A) : Prop :=
  i ∈ S ∧ j ∉ S ∧ ∀ u v, G.Adj u v → s(u, v) ≠ s(i, j) → (u ∈ S ↔ v ∈ S)

private theorem boundary_mem_reachable {A : Type*} {G : SimpleGraph A} {S : Set A} {i j u v : A}
    (h : Boundary G S i j) (hp : (G.deleteEdges {s(i, j)}).Reachable u v) :
    u ∈ S ↔ v ∈ S := by
  obtain ⟨p⟩ := hp
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
    obtain ⟨ha, he⟩ := deleteEdges_adj.mp huv
    exact (h.2.2 u v ha he).trans ih

private theorem reachable_delete_cover {A : Type*} {G : SimpleGraph A} (i j x : A)
    (h : G.Reachable i x) : (G.deleteEdges {s(i, j)}).Reachable i x ∨
      (G.deleteEdges {s(i, j)}).Reachable j x := by
  have aux {u v : A} (p : G.Walk u v)
      (hu : (G.deleteEdges {s(i, j)}).Reachable i u ∨
        (G.deleteEdges {s(i, j)}).Reachable j u) :
      (G.deleteEdges {s(i, j)}).Reachable i v ∨
        (G.deleteEdges {s(i, j)}).Reachable j v := by
    induction p with
    | nil => exact hu
    | @cons u v w huv p ih =>
      apply ih
      by_cases he : s(u, v) = s(i, j)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr Reachable.rfl
        · exact Or.inl Reachable.rfl
      · have hv : (G.deleteEdges {s(i, j)}).Adj u v := deleteEdges_adj.mpr ⟨huv, he⟩
        exact hu.imp (fun h => h.trans hv.reachable) (fun h => h.trans hv.reachable)
  obtain ⟨p⟩ := h
  exact aux p (Or.inl Reachable.rfl)

private theorem boundary_side {A : Type*} {G : SimpleGraph A} (hG : G.Connected)
    {S : Set A} {i j : A} (h : Boundary G S i j) :
    {x | (G.deleteEdges {s(i, j)}).Reachable i x} = S := by
  ext x
  constructor
  · intro hx
    exact (boundary_mem_reachable h hx).mp h.1
  · intro hx
    rcases reachable_delete_cover i j x (hG i x) with hi | hj
    · exact hi
    · exact False.elim (h.2.1 ((boundary_mem_reachable h hj).mpr hx))

private theorem boundary_glue_left {A B : Type} {G : SimpleGraph A} (H : SimpleGraph B)
    {S : Set A} {u v : A} (h : Boundary G S u v) (a : A) (b : B) (ha : a ∉ S) :
    Boundary (glue G H a b) (Sum.inl '' S) (.inl u) (.inl v) := by
  refine ⟨⟨u, h.1, rfl⟩, by simpa using h.2.1, ?_⟩
  rintro (x | x) (y | y) hxy hne
  · have hadj : G.Adj x y := by simpa [glue, edge_adj] using hxy
    have he : s(x, y) ≠ s(u, v) := fun he => hne (congrArg (Sym2.map Sum.inl) he)
    simpa using h.2.2 x y hadj he
  · obtain ⟨rfl, rfl⟩ : x = a ∧ y = b := by simpa [glue, edge_adj] using hxy
    simp [ha]
  · obtain ⟨rfl, rfl⟩ : x = b ∧ y = a := by simpa [glue, edge_adj] using hxy
    simp [ha]
  · simp

private theorem boundary_glue_right {A B : Type} (G : SimpleGraph A) {H : SimpleGraph B}
    {S : Set B} {u v : B} (h : Boundary H S u v) (a : A) (b : B) (hb : b ∉ S) :
    Boundary (glue G H a b) (Sum.inr '' S) (.inr u) (.inr v) := by
  refine ⟨⟨u, h.1, rfl⟩, by simpa using h.2.1, ?_⟩
  rintro (x | x) (y | y) hxy hne
  · simp
  · obtain ⟨rfl, rfl⟩ : x = a ∧ y = b := by simpa [glue, edge_adj] using hxy
    simp [hb]
  · obtain ⟨rfl, rfl⟩ : x = b ∧ y = a := by simpa [glue, edge_adj] using hxy
    simp [hb]
  · have hadj : H.Adj x y := by simpa [glue, edge_adj] using hxy
    have he : s(x, y) ≠ s(u, v) := fun he => hne (congrArg (Sym2.map Sum.inr) he)
    simpa using h.2.2 x y hadj he

private theorem boundary_glue_root_left {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B)
    (a : A) (b : B) : Boundary (glue G H a b) (Sum.inl '' Set.univ) (.inl a) (.inr b) := by
  refine ⟨by simp, by simp, ?_⟩
  rintro (x | x) (y | y) hxy hne
  · simp
  · obtain ⟨rfl, rfl⟩ : x = a ∧ y = b := by simpa [glue, edge_adj] using hxy
    exact False.elim (hne rfl)
  · obtain ⟨rfl, rfl⟩ : x = b ∧ y = a := by simpa [glue, edge_adj] using hxy
    exact False.elim (hne (Sym2.eq_swap))
  · simp

private theorem boundary_compl {A : Type*} {G : SimpleGraph A} {S : Set A} {i j : A}
    (h : Boundary G S i j) : Boundary G Sᶜ j i := by
  refine ⟨h.2.1, by simpa using h.1, ?_⟩
  intro u v huv hne
  exact not_congr (h.2.2 u v huv (by simpa [Sym2.eq_swap] using hne))

private theorem boundary_glue_root_right {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B)
    (a : A) (b : B) : Boundary (glue G H a b) (Sum.inr '' Set.univ) (.inr b) (.inl a) := by
  convert boundary_compl (boundary_glue_root_left G H a b) using 1
  ext (x | x) <;> simp

private def region : (t : Shape) → Nodes t → Set (Nodes t)
  | .tip, _ => Set.univ
  | .fork _ _, .inl (.inl _) => Set.univ
  | .fork a _, .inl (.inr x) => (fun y => Sum.inl (Sum.inr y)) '' region a x
  | .fork _ b, .inr x => Sum.inr '' region b x

private theorem region_root (t : Shape) : region t (root t) = Set.univ := by
  cases t <;> rfl

private theorem root_not_region (t : Shape) (x : Nodes t) (hx : x ≠ root t) :
    root t ∉ region t x := by
  cases t with
  | nil => exact False.elim (hx (Subsingleton.elim _ _))
  | node _ a b =>
    rcases x with (u | x) | x
    · exact False.elim (hx (Subsingleton.elim u PUnit.unit ▸ rfl))
    · simp [root, region]
    · simp [root, region]

private theorem region_leaf (t : Shape) (x : Nodes t) (y : Leaves t) :
    leaf t y ∈ region t x ↔ y ∈ part t x := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind a b ia ib =>
    rcases x with (u | x) | x
    · rfl
    · cases y with
      | inl y => simpa [leaf, region, part] using ia x y
      | inr y => simp [leaf, region, part]
    · cases y with
      | inl y => simp [leaf, region, part]
      | inr y => simpa [leaf, region, part] using ib x y

private theorem boundary_root_ne {t : Shape} {i j : Nodes t}
    (h : Boundary (tree t) (region t i) i j) : i ≠ root t := by
  intro hi
  exact h.2.1 (by rw [hi, region_root]; trivial)

private theorem tree_boundary (t : Shape) {u v : Nodes t} (h : (tree t).Adj u v) :
    Boundary (tree t) (region t u) u v ∨ Boundary (tree t) (region t v) v u := by
  induction t using BinaryTree.unitRecOn with
  | base => exact False.elim h
  | ind a b ia ib =>
    rcases u with (u | u) | u <;> rcases v with (v | v) | v
    · cases u
      cases v
      simp [tree, glue] at h
    · cases u
      have hv : v = root a := by simpa [tree, glue, edge_adj] using h
      subst v
      right
      have hb := boundary_glue_root_right (⊥ : SimpleGraph PUnit) (tree a) PUnit.unit (root a)
      have hf := boundary_glue_left (tree b) hb (.inl PUnit.unit) (root b) (by simp)
      simpa [tree, region, region_root, Set.image_image, ← Set.range_comp,
        Function.comp_def] using hf
    · cases u
      have hv : v = root b := by simpa [tree, glue, edge_adj] using h
      subst v
      right
      simpa [tree, region, region_root] using
        boundary_glue_root_right (glue ⊥ (tree a) PUnit.unit (root a)) (tree b)
          (.inl PUnit.unit) (root b)
    · cases v
      have hu : u = root a := by simpa [tree, glue, edge_adj] using h
      subst u
      left
      have hb := boundary_glue_root_right (⊥ : SimpleGraph PUnit) (tree a) PUnit.unit (root a)
      have hf := boundary_glue_left (tree b) hb (.inl PUnit.unit) (root b) (by simp)
      simpa [tree, region, region_root, Set.image_image, ← Set.range_comp,
        Function.comp_def] using hf
    · have ha : (tree a).Adj u v := by simpa [tree, glue, edge_adj] using h
      rcases ia ha with hu | hv
      · left
        have hb := boundary_glue_right (⊥ : SimpleGraph PUnit) hu PUnit.unit (root a)
          (root_not_region a u (boundary_root_ne hu))
        have hf := boundary_glue_left (tree b) hb (.inl PUnit.unit) (root b) (by simp)
        simpa [tree, region, Set.image_image, ← Set.range_comp, Function.comp_def] using hf
      · right
        have hb := boundary_glue_right (⊥ : SimpleGraph PUnit) hv PUnit.unit (root a)
          (root_not_region a v (boundary_root_ne hv))
        have hf := boundary_glue_left (tree b) hb (.inl PUnit.unit) (root b) (by simp)
        simpa [tree, region, Set.image_image, ← Set.range_comp, Function.comp_def] using hf
    · simp [tree, glue, edge_adj] at h
    · cases v
      have hu : u = root b := by simpa [tree, glue, edge_adj] using h
      subst u
      left
      simpa [tree, region, region_root] using
        boundary_glue_root_right (glue ⊥ (tree a) PUnit.unit (root a)) (tree b)
          (.inl PUnit.unit) (root b)
    · simp [tree, glue, edge_adj] at h
    · have hb : (tree b).Adj u v := by simpa [tree, glue, edge_adj] using h
      rcases ib hb with hu | hv
      · left
        exact boundary_glue_right (glue ⊥ (tree a) PUnit.unit (root a)) hu
          (Sum.inl PUnit.unit) (root b)
          (root_not_region b u (boundary_root_ne hu))
      · right
        exact boundary_glue_right (glue ⊥ (tree a) PUnit.unit (root a)) hv
          (Sum.inl PUnit.unit) (root b)
          (root_not_region b v (boundary_root_ne hv))

private def finalTree (a b : Shape) : SimpleGraph (Nodes a ⊕ Nodes b) :=
  glue (tree a) (tree b) (root a) (root b)

private def finalLeaf (a b : Shape) : Leaves (.fork a b) → Nodes a ⊕ Nodes b :=
  Sum.map (leaf a) (leaf b)

private def finalRegion (a b : Shape) : Nodes a ⊕ Nodes b → Set (Nodes a ⊕ Nodes b)
  | .inl x => Sum.inl '' region a x
  | .inr x => Sum.inr '' region b x

private def finalPart (a b : Shape) : Nodes a ⊕ Nodes b → Set (Leaves (.fork a b))
  | .inl x => Sum.inl '' part a x
  | .inr x => Sum.inr '' part b x

private theorem final_leaf_region (a b : Shape) (x : Nodes a ⊕ Nodes b)
    (y : Leaves (.fork a b)) : finalLeaf a b y ∈ finalRegion a b x ↔ y ∈ finalPart a b x := by
  cases x <;> cases y <;> simp [finalLeaf, finalRegion, finalPart, region_leaf]

private theorem final_boundary (a b : Shape) {u v : Nodes a ⊕ Nodes b}
    (h : (finalTree a b).Adj u v) :
    Boundary (finalTree a b) (finalRegion a b u) u v ∨
      Boundary (finalTree a b) (finalRegion a b v) v u := by
  rcases u with u | u <;> rcases v with v | v
  · have ha : (tree a).Adj u v := by simpa [finalTree, glue, edge_adj] using h
    rcases tree_boundary a ha with hu | hv
    · exact Or.inl (boundary_glue_left _ hu (root a) (root b)
        (root_not_region a u (boundary_root_ne hu)))
    · exact Or.inr (boundary_glue_left _ hv (root a) (root b)
        (root_not_region a v (boundary_root_ne hv)))
  · obtain ⟨rfl, rfl⟩ : u = root a ∧ v = root b := by
      simpa [finalTree, glue, edge_adj] using h
    left
    simpa [finalTree, finalRegion, region_root] using
      boundary_glue_root_left (tree a) (tree b) (root a) (root b)
  · obtain ⟨rfl, rfl⟩ : u = root b ∧ v = root a := by
      simpa [finalTree, glue, edge_adj] using h
    left
    simpa [finalTree, finalRegion, region_root] using
      boundary_glue_root_right (tree a) (tree b) (root a) (root b)
  · have hb : (tree b).Adj u v := by simpa [finalTree, glue, edge_adj] using h
    rcases tree_boundary b hb with hu | hv
    · exact Or.inl (boundary_glue_right _ hu (root a) (root b)
        (root_not_region b u (boundary_root_ne hu)))
    · exact Or.inr (boundary_glue_right _ hv (root a) (root b)
        (root_not_region b v (boundary_root_ne hv)))

private theorem final_degree_left (a b : Shape) (x : Nodes a) :
    ((finalTree a b).neighborSet (.inl x)).ncard = degree a x :=
  ncard_neighbor_glue_inl (tree a) (tree b) (root a) x (root b)

private theorem final_degree_right (a b : Shape) (x : Nodes b) :
    ((finalTree a b).neighborSet (.inr x)).ncard = degree b x :=
  ncard_neighbor_glue_inr (tree a) (tree b) (root a) (root b) x

private theorem final_leaf_injective (a b : Shape) : Function.Injective (finalLeaf a b) := by
  rintro (x | x) (y | y) h
  · exact congrArg Sum.inl (leaf_injective a (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (leaf_injective b (Sum.inr.inj h))

private theorem final_range_leaf (a b : Shape) (x : Nodes a ⊕ Nodes b) :
    x ∈ Set.range (finalLeaf a b) ↔ ((finalTree a b).neighborSet x).ncard = 1 := by
  cases x with
  | inl x =>
    rw [final_degree_left, ← range_leaf]
    simp [finalLeaf]
  | inr x =>
    rw [final_degree_right, ← range_leaf]
    simp [finalLeaf]

private noncomputable def decomposition {V : Type*} (a b : Shape)
    (e : Leaves (.fork a b) ≃ V) : RankDecomposition V where
  ι := Nodes a ⊕ Nodes b
  T := finalTree a b
  isTree := glue_isTree (root a) (root b) (tree_isTree a) (tree_isTree b)
  degree_one_or_three := fun x => by
    cases x with
    | inl x => rw [final_degree_left]; exact degree_one_or_three a x
    | inr x => rw [final_degree_right]; exact degree_one_or_three b x
  leaf := ⟨finalLeaf a b ∘ e.symm, (final_leaf_injective a b).comp e.symm.injective⟩
  range_leaf := by
    ext x
    change (∃ y : V, finalLeaf a b (e.symm y) = x) ↔
      ((finalTree a b).neighborSet x).ncard = 1
    rw [← final_range_leaf]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e.symm y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e y, by simp⟩


private theorem decomposition_side {V : Type*} (a b : Shape) (e : Leaves (.fork a b) ≃ V)
    {i j : Nodes a ⊕ Nodes b} (h : Boundary (finalTree a b) (finalRegion a b i) i j) :
    (decomposition a b e).side i j = e '' finalPart a b i := by
  have hnodes := boundary_side (glue_isTree (root a) (root b) (tree_isTree a)
    (tree_isTree b)).connected h
  change {x | ((finalTree a b).deleteEdges {s(i, j)}).Reachable i x} =
    finalRegion a b i at hnodes
  ext x
  change (finalLeaf a b (e.symm x) ∈
    {z | ((finalTree a b).deleteEdges {s(i, j)}).Reachable i z}) ↔ _
  rw [hnodes, final_leaf_region]
  constructor
  · intro hx
    exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

private theorem decomposition_side_compl {V : Type*} (a b : Shape)
    (e : Leaves (.fork a b) ≃ V) {i j : Nodes a ⊕ Nodes b}
    (h : Boundary (finalTree a b) (finalRegion a b j) j i) :
    (decomposition a b e).side i j = ((decomposition a b e).side j i)ᶜ := by
  have ht : (finalTree a b).Connected :=
    (glue_isTree (root a) (root b) (tree_isTree a) (tree_isTree b)).connected
  have hi := boundary_side ht (boundary_compl h)
  have hj := boundary_side ht h
  ext x
  change (finalLeaf a b (e.symm x) ∈ {z | ((finalTree a b).deleteEdges {s(i, j)}).Reachable i z}) ↔
    finalLeaf a b (e.symm x) ∉ {z | ((finalTree a b).deleteEdges {s(j, i)}).Reachable j z}
  rw [hi, hj]
  rfl


private theorem cutRank_le_separator {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S B : Set V) (hB : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x ∈ B ∨ y ∈ B) :
    G.cutRank S ≤ B.ncard := by
  classical
  let A := G.adjMatrix (ZMod 2)
  let L : Matrix S B (ZMod 2) := fun x b =>
    if x.val ∈ B then if x.val = b.val then 1 else 0
    else if b.val ∈ S then 0 else A x b
  let R : Matrix B ↥Sᶜ (ZMod 2) := fun b y =>
    if b.val ∈ S then A b y else if b.val = y.val then 1 else 0
  have hmat : A.submatrix (fun x : S => x.val) (fun y : ↥Sᶜ => y.val) = L * R := by
    ext x y
    change A x y = ∑ b : B, L x b * R b y
    by_cases hx : x.val ∈ B
    · rw [Finset.sum_eq_single (⟨x, hx⟩ : B)]
      · simp [L, R, hx, x.property]
      · intro b _ hb
        have hne : x.val ≠ b.val := fun h => hb (Subtype.ext h.symm)
        simp [L, hx, hne]
      · simp
    · by_cases hy : y.val ∈ B
      · rw [Finset.sum_eq_single (⟨y, hy⟩ : B)]
        · have hyS : y.val ∉ S := y.property
          simp [L, R, hx, hyS]
        · intro b _ hb
          by_cases hbS : b.val ∈ S
          · simp [L, hx, hbS]
          · have hne : b.val ≠ y.val := fun h => hb (Subtype.ext h)
            simp [R, hbS, hne]
        · simp
      · have hxy : ¬ G.Adj x y := fun h => (hB x x.property y y.property h).elim hx hy
        rw [Finset.sum_eq_zero]
        · simp [A, adjMatrix_apply, hxy]
        · intro b _
          by_cases hbS : b.val ∈ S
          · simp [L, hx, hbS]
          · have hne : b.val ≠ y.val := fun h => hy (h ▸ b.property)
            simp [R, hbS, hne]
  change (A.submatrix (fun x : S => x.val) (fun y : ↥Sᶜ => y.val)).rank ≤ B.ncard
  rw [hmat]
  have hcard : Fintype.card B = B.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans_eq hcard)

private def Hierarchy {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (S : Set V) : Prop :=
  S = ∅ ∨ ∃ t : Shape, ∃ e : Leaves t ≃ S,
    ∀ i, G.cutRank ((fun x => (e x).val) '' part t i) ≤ k

private theorem hierarchy_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) {k : ℕ} (hk : 1 ≤ k) : Hierarchy G k {v} := by
  classical
  let e : Leaves .tip ≃ ↥({v} : Set V) := Equiv.ofUnique _ _
  refine Or.inr ⟨.tip, e, fun i => ?_⟩
  have himage : (fun x => (e x).val) '' part .tip i = {v} := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact (e y).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, Set.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
  rw [himage]
  exact (cutRank_le_separator G {v} {v} (fun _ hx _ _ _ => Or.inl hx)).trans
    (by simpa using hk)

private theorem hierarchy_union {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S U : Set V} (hS : Hierarchy G k S) (hU : Hierarchy G k U)
    (hd : Disjoint S U) (hcut : G.cutRank (S ∪ U) ≤ k) : Hierarchy G k (S ∪ U) := by
  classical
  rcases hS with rfl | ⟨a, e, ha⟩
  · simpa using hU
  rcases hU with rfl | ⟨b, f, hb⟩
  · rw [Set.union_empty]
    exact Or.inr ⟨a, e, ha⟩
  let ef : Leaves (.fork a b) ≃ ↥(S ∪ U) :=
    (Equiv.sumCongr e f).trans (Equiv.Set.union hd).symm
  refine Or.inr ⟨.fork a b, ef, ?_⟩
  rintro ((u | i) | j)
  · have himage : (fun x => (ef x).val) '' part (.fork a b) (.inl (.inl u)) = S ∪ U := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact (ef y).property
      · intro hx
        exact ⟨ef.symm ⟨x, hx⟩, Set.mem_univ _, congrArg Subtype.val (ef.apply_symm_apply _)⟩
    simpa only [himage] using hcut
  · have himage : (fun x => (ef x).val) '' part (.fork a b) (.inl (.inr i)) =
        (fun x => (e x).val) '' part a i := by
      rw [part, Set.image_image]
      rfl
    simpa only [himage] using ha i
  · have himage : (fun x => (ef x).val) '' part (.fork a b) (.inr j) =
        (fun x => (f x).val) '' part b j := by
      rw [part, Set.image_image]
      rfl
    simpa only [himage] using hb j

private def Branch {A : Type*} (T : SimpleGraph A) (c t : A) : Set A :=
  {x | (T.deleteEdges {s(c, t)}).Reachable c x}

private def ConstOff {A : Type*} (T : SimpleGraph A) (t : A) (U : Set A) : Prop :=
  ∀ u v, T.Adj u v → u ≠ t → v ≠ t → (u ∈ U ↔ v ∈ U)

private theorem constOff_branch_right {A : Type*} (T : SimpleGraph A) (c t : A) :
    ConstOff T t (Branch T c t) := by
  intro u v huv hut hvt
  have he : s(u, v) ≠ s(c, t) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hvt rfl
    · exact hut rfl
  have hadj : (T.deleteEdges {s(c, t)}).Adj u v := deleteEdges_adj.mpr ⟨huv, he⟩
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

private theorem constOff_branch_left {A : Type*} (T : SimpleGraph A) (c t : A) :
    ConstOff T c (Branch T c t) := by
  intro u v huv huc hvc
  have he : s(u, v) ≠ s(c, t) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact huc rfl
    · exact hvc rfl
  have hadj : (T.deleteEdges {s(c, t)}).Adj u v := deleteEdges_adj.mpr ⟨huv, he⟩
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

private theorem walk_mem_iff_constOff {A : Type*} {T : SimpleGraph A} {t : A} {U : Set A}
    (hU : ConstOff T t U) {u v : A} (p : T.Walk u v)
    (hp : ∀ x ∈ p.support, x ≠ t) : u ∈ U ↔ v ∈ U := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
    have hp' : ∀ x ∈ p.support, x ≠ t := fun x hx => hp x (by simp [hx])
    exact (hU u v huv (hp u (by simp)) (hp' v p.start_mem_support)).trans (ih hp')

private def Uniform {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    (t : D.ι) (S : Set V) : Prop :=
  ∀ x y, G.Adj x y → x ∉ D.bag t → y ∉ D.bag t → (x ∈ S ↔ y ∈ S)

private theorem uniform_preimage {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    (f : V → D.ι) (hf : ∀ v, v ∈ D.bag (f v)) (t : D.ι) (U : Set D.ι)
    (hU : ConstOff D.T t U) : Uniform D t (f ⁻¹' U) := by
  intro x y hxy hx hy
  obtain ⟨z, hxz, hyz⟩ := D.edge_mem x y hxy
  obtain ⟨p, hp, _⟩ := D.isTree.existsUnique_path (f x) z
  obtain ⟨q, hq, _⟩ := D.isTree.existsUnique_path z (f y)
  have hpt : ∀ s ∈ p.support, s ≠ t := by
    intro s hs hst
    subst s
    exact hx (D.coherent (f x) z t p hp hs ⟨hf x, hxz⟩)
  have hqt : ∀ s ∈ q.support, s ≠ t := by
    intro s hs hst
    subst s
    exact hy (D.coherent z (f y) t q hq hs ⟨hyz, hf y⟩)
  exact (walk_mem_iff_constOff hU p hpt).trans (walk_mem_iff_constOff hU q hqt)

private theorem uniform_union {V : Type*} {G : SimpleGraph V} {D : G.TreeDecomposition}
    {t : D.ι} {S U : Set V} (hS : Uniform D t S) (hU : Uniform D t U) :
    Uniform D t (S ∪ U) := by
  intro x y hxy hx hy
  exact or_congr (hS x y hxy hx hy) (hU x y hxy hx hy)

private theorem uniform_empty {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    (t : D.ι) : Uniform D t ∅ := by
  intro x y _ _ _
  simp

private theorem uniform_singleton {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    {t : D.ι} {v : V} (hv : v ∈ D.bag t) : Uniform D t {v} := by
  intro x y _ hx hy
  have hxv : x ≠ v := fun h => hx (h ▸ hv)
  have hyv : y ≠ v := fun h => hy (h ▸ hv)
  simp [hxv, hyv]

private theorem uniform_cutRank {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : G.TreeDecomposition) {k : ℕ} (hD : D.HasWidthAtMost k) {t : D.ι} {S : Set V}
    (hS : Uniform D t S) : G.cutRank S ≤ k + 1 := by
  apply (cutRank_le_separator G S (D.bag t) ?_).trans
    (Set.encard_le_coe_iff_finite_ncard_le.mp (hD t)).2
  intro x hx y hy hxy
  by_cases hxt : x ∈ D.bag t
  · exact Or.inl hxt
  by_cases hyt : y ∈ D.bag t
  · exact Or.inr hyt
  exact False.elim (hy ((hS x y hxy hxt hyt).mp hx))

private theorem branch_not_parent {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {c t : A} (hct : T.Adj c t) : t ∉ Branch T c t := by
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hct))

private theorem branch_region_iff {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t c x : A} {U : Set A} (hU : ConstOff T t U) (hct : T.Adj c t)
    (hx : x ∈ Branch T c t) : c ∈ U ↔ x ∈ U := by
  classical
  obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hx
  have hpt : ∀ s ∈ p.support, s ≠ t := by
    intro s hs hst
    subst s
    exact branch_not_parent hT hct (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p.takeUntil t hs, fun he => hp (p.edges_takeUntil_subset_edges hs he)⟩)
  exact walk_mem_iff_constOff hU p hpt

private theorem branch_subset_region {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t c : A} {U : Set A} (hU : ConstOff T t U) (hc : c ∈ U) (hct : T.Adj c t) :
    Branch T c t ⊆ U :=
  fun _ hx => (branch_region_iff hT hU hct hx).mp hc

private theorem exists_branch {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t x : A} (hxt : x ≠ t) : ∃ c, T.Adj t c ∧ x ∈ Branch T c t := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path t x
  obtain ⟨c, htc, q, rfl⟩ := p.exists_eq_cons_of_ne hxt.symm
  refine ⟨c, htc, reachable_deleteEdges_iff_exists_walk.mpr ⟨q, ?_⟩⟩
  have ht := hp.isTrail.edges_nodup
  rw [Walk.edges_cons] at ht
  rw [Sym2.eq_swap]
  exact (List.nodup_cons.mp ht).1

private theorem branch_not_sibling {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t c d : A} (htc : T.Adj t c) (htd : T.Adj t d) (hcd : c ≠ d) :
    c ∉ Branch T d t := by
  intro hc
  have he : s(c, t) ≠ s(d, t) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hcd h
    · exact htc.symm.ne h
  have hadj : (T.deleteEdges {s(d, t)}).Adj c t := deleteEdges_adj.mpr ⟨htc.symm, he⟩
  exact branch_not_parent hT htd.symm (hc.trans hadj.reachable)

private theorem branches_disjoint {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t c d : A} (htc : T.Adj t c) (htd : T.Adj t d) (hcd : c ≠ d) :
    Disjoint (Branch T c t) (Branch T d t) := by
  apply Set.disjoint_left.mpr
  intro x hxc hxd
  exact branch_not_sibling hT htc htd hcd
    ((branch_region_iff hT (constOff_branch_right T d t) htc.symm hxc).mpr hxd)

private theorem hierarchy_finset_union {V I : Type*} [Fintype V] {G : SimpleGraph V}
    (D : G.TreeDecomposition) {k : ℕ} (hD : D.HasWidthAtMost k) (t : D.ι)
    (S : I → Set V) (K : Finset I) (hS : ∀ i ∈ K, Hierarchy G (k + 1) (S i))
    (hU : ∀ i ∈ K, Uniform D t (S i))
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (S i) (S j)) :
    Hierarchy G (k + 1) (⋃ i ∈ K, S i) ∧ Uniform D t (⋃ i ∈ K, S i) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨Or.inl rfl, uniform_empty D t⟩
  | insert a K ha ih =>
    have hi := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
      (fun i hi => hU i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)
    have heq : (⋃ i ∈ insert a K, S i) = S a ∪ ⋃ i ∈ K, S i := by
      ext x
      simp
    rw [heq]
    have hUa := hU a (Finset.mem_insert_self a K)
    have hUnion := uniform_union hUa hi.2
    refine ⟨hierarchy_union (hS a (Finset.mem_insert_self a K)) hi.1 ?_
      (uniform_cutRank D hD hUnion), hUnion⟩
    apply Set.disjoint_left.mpr
    intro x hxa hxK
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hxK
    exact Set.disjoint_left.mp (hd a (Finset.mem_insert_self a K) i
      (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))) hxa hxi

private theorem hierarchy_region {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : G.TreeDecomposition) {k : ℕ} (hD : D.HasWidthAtMost k)
    (f : V → D.ι) (hf : ∀ v, v ∈ D.bag (f v))
    (U : Set D.ι) (t : D.ι) (ht : t ∈ U) (hU : ConstOff D.T t U) :
    Hierarchy G (k + 1) (f ⁻¹' U) := by
  classical
  let _ := D.finite
  let _ := Fintype.ofFinite D.ι
  have aux : ∀ n : ℕ, ∀ U : Set D.ι, U.ncard = n → ∀ t : D.ι, t ∈ U →
      ConstOff D.T t U → Hierarchy G (k + 1) (f ⁻¹' U) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hn t ht hU
      let S : V ⊕ D.ι → Set V
        | .inl v => if f v = t then {v} else ∅
        | .inr c => if D.T.Adj t c ∧ c ∈ U then f ⁻¹' Branch D.T c t else ∅
      have hS : ∀ i, Hierarchy G (k + 1) (S i) := by
        intro i
        cases i with
        | inl v =>
          dsimp only [S]
          split_ifs
          · exact hierarchy_singleton G v (by omega)
          · exact Or.inl rfl
        | inr c =>
          dsimp only [S]
          split_ifs with hc
          · have hsub := branch_subset_region D.isTree hU hc.2 hc.1.symm
            have hproper : Branch D.T c t ⊂ U := by
              refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
              intro heq
              apply branch_not_parent D.isTree hc.1.symm
              rw [heq]
              exact ht
            have hlt := Set.ncard_lt_ncard hproper (Set.toFinite U)
            exact ih (Branch D.T c t).ncard (hlt.trans_eq hn) (Branch D.T c t) rfl c
              Reachable.rfl (constOff_branch_left D.T c t)
          · exact Or.inl rfl
      have hSep : ∀ i, Uniform D t (S i) := by
        intro i
        cases i with
        | inl v =>
          dsimp only [S]
          split_ifs with hv
          · exact uniform_singleton D (hv ▸ hf v)
          · exact uniform_empty D t
        | inr c =>
          dsimp only [S]
          split_ifs
          · exact uniform_preimage D f hf t (Branch D.T c t)
              (constOff_branch_right D.T c t)
          · exact uniform_empty D t
      have hdis : ∀ i j : V ⊕ D.ι, i ≠ j → Disjoint (S i) (S j) := by
        intro i j hij
        cases i with
        | inl v =>
          cases j with
          | inl w =>
            dsimp only [S]
            split_ifs
            · exact Set.disjoint_singleton.mpr (fun h => hij (congrArg Sum.inl h))
            all_goals simp
          | inr c =>
            dsimp only [S]
            split_ifs with hv hc
            · apply Set.disjoint_left.mpr
              intro x hx hxB
              have hxv : x = v := hx
              subst x
              exact branch_not_parent D.isTree hc.1.symm (hv ▸ hxB)
            all_goals simp
        | inr c =>
          cases j with
          | inl v =>
            dsimp only [S]
            split_ifs with hc hv
            · apply Set.disjoint_left.mpr
              intro x hxB hx
              have hxv : x = v := hx
              subst x
              exact branch_not_parent D.isTree hc.1.symm (hv ▸ hxB)
            all_goals simp
          | inr d =>
            dsimp only [S]
            split_ifs with hc hd
            · exact (branches_disjoint D.isTree hc.1 hd.1
                (fun h => hij (congrArg Sum.inr h))).preimage f
            all_goals simp
      have hcover : (⋃ i, S i) = f ⁻¹' U := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          cases i with
          | inl v =>
            dsimp only [S] at hi
            split_ifs at hi with hv
            · have hxv : x = v := hi
              subst x
              change f v ∈ U
              simpa only [hv] using ht
            · exact False.elim hi
          | inr c =>
            dsimp only [S] at hi
            split_ifs at hi with hc
            · exact branch_subset_region D.isTree hU hc.2 hc.1.symm hi
            · exact False.elim hi
        · intro hx
          by_cases hxt : f x = t
          · apply Set.mem_iUnion.mpr
            exact ⟨.inl x, by simp [S, hxt]⟩
          · obtain ⟨c, htc, hxc⟩ := exists_branch D.isTree hxt
            have hcU := (branch_region_iff D.isTree hU htc.symm hxc).mpr hx
            apply Set.mem_iUnion.mpr
            refine ⟨.inr c, ?_⟩
            have hc : D.T.Adj t c ∧ c ∈ U := ⟨htc, hcU⟩
            simpa only [S, ite_eq_left hc, Set.mem_preimage] using hxc
      have hAll := (hierarchy_finset_union D hD t S Finset.univ
        (fun i _ => hS i) (fun i _ => hSep i) (fun i _ j _ hij => hdis i j hij)).1
      have hAll' : Hierarchy G (k + 1) (⋃ i, S i) := by simpa using hAll
      simpa only [hcover] using hAll'
  exact aux U.ncard U rfl t ht hU

private theorem hierarchy_hasRankWidthAtMost {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (h : Hierarchy G k Set.univ) : G.HasRankWidthAtMost k := by
  classical
  rcases h with he | ⟨t, e, ht⟩
  · have : IsEmpty V := ⟨fun v => Set.notMem_empty v (he ▸ Set.mem_univ v)⟩
    exact Or.inl (by simp)
  let eV : Leaves t ≃ V := e.trans (Equiv.Set.univ V)
  cases t with
  | nil => exact Or.inl (by simpa using (Fintype.card_congr eV.symm).le)
  | node _ a b =>
    refine Or.inr ⟨decomposition a b eV, ?_⟩
    have hr (x : Nodes a ⊕ Nodes b) : G.cutRank (eV '' finalPart a b x) ≤ k := by
      cases x with
      | inl x => exact ht (.inl (.inr x))
      | inr x => exact ht (.inr x)
    intro i j hij
    change (finalTree a b).Adj i j at hij
    rcases final_boundary a b hij with hi | hj
    · rw [decomposition_side a b eV hi]
      exact hr i
    · rw [decomposition_side_compl a b eV hj, cutRank_compl,
        decomposition_side a b eV hj]
      exact hr j

/-- **Rank-width is at most tree-width plus one.** A finite graph of tree-width at most `k` has
rank-width at most `k + 1` (Oum, *Rank-width: algorithmic and structural results*,
arXiv:1601.03800v2, Section 4.2, citing S. Oum, *Rank-width is less than or equal to
branch-width*, J. Graph Theory, 2008). The converse fails: complete graphs have rank-width at
most one (`SimpleGraph.cutRank_top_le_one`) but unbounded tree-width
(`SimpleGraph.hasTreewidthAtMost_top_iff`). -/
public theorem hasRankWidthAtMost_succ {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTreewidthAtMost k) : G.HasRankWidthAtMost (k + 1) := by
  classical
  obtain ⟨D, hD⟩ := h
  let f (v : V) : D.ι := (D.cover v).choose
  have hf : ∀ v, v ∈ D.bag (f v) := fun v => (D.cover v).choose_spec
  obtain ⟨t⟩ := D.isTree.connected.nonempty
  apply hierarchy_hasRankWidthAtMost
  have hU : ConstOff D.T t Set.univ := by intro u v _ _ _; rfl
  simpa only [Set.preimage_univ] using
    hierarchy_region D hD f hf Set.univ t (Set.mem_univ t) hU

end SimpleGraph.HasTreewidthAtMost
