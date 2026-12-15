/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Blowup

/-!
# Sides from the graph of a tree

For the graph `uEdgesG T` of an unrooted tree with distinct labels, the edges correspond, in
order, to the recorded sides `utreeEdges T`, and two leaves are joined by a walk avoiding an
edge exactly when they lie on the same side of it. Consequently a weighted, leaf-fixing,
vertex-injective map of all edges of one tree into another preserves sides, and regular
phylogenies with different split sets are at blow-up distance at least `1`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {n : ℕ}

/-! ### Walks avoiding an edge -/

/- `u` and `v` are joined by an edge of `E`, in either orientation. -/
def Adj (E : List (BVert n × BVert n × ℝ)) (u v : BVert n) : Prop :=
  ∃ w, (u, v, w) ∈ E ∨ (v, u, w) ∈ E

/- `u` and `v` are joined by an edge of `E` other than the edge with endpoints `a`, `b`. -/
def AdjAvoid (E : List (BVert n × BVert n × ℝ)) (a b u v : BVert n) : Prop :=
  Adj E u v ∧ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a))

/- Walks along edges of `E` avoiding the edge with endpoints `a`, `b`. -/
def Reach (E : List (BVert n × BVert n × ℝ)) (a b : BVert n) : BVert n → BVert n → Prop :=
  Relation.ReflTransGen (AdjAvoid E a b)

theorem adj_symm {E : List (BVert n × BVert n × ℝ)} {u v : BVert n} (h : Adj E u v) :
    Adj E v u := by
  obtain ⟨w, h | h⟩ := h
  · exact ⟨w, Or.inr h⟩
  · exact ⟨w, Or.inl h⟩

theorem adjAvoid_symm {E : List (BVert n × BVert n × ℝ)} {a b u v : BVert n}
    (h : AdjAvoid E a b u v) : AdjAvoid E a b v u :=
  ⟨adj_symm h.1, fun h' => h.2 (by tauto)⟩

theorem reach_symm {E : List (BVert n × BVert n × ℝ)} {a b u v : BVert n}
    (h : Reach E a b u v) : Reach E a b v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (adjAvoid_symm hst) ih

theorem reach_of_imp {E E' : List (BVert n × BVert n × ℝ)} {a b a' b' : BVert n}
    (himp : ∀ x y, AdjAvoid E a b x y → AdjAvoid E' a' b' x y) {u v : BVert n}
    (h : Reach E a b u v) : Reach E' a' b' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (himp _ _ hst)

theorem reach_swap {E : List (BVert n × BVert n × ℝ)} {a b u v : BVert n} :
    Reach E a b u v ↔ Reach E b a u v := by
  have : ∀ x y, AdjAvoid E a b x y ↔ AdjAvoid E b a x y := fun x y => by
    unfold AdjAvoid; tauto
  constructor <;> intro h <;> refine reach_of_imp (fun x y => ?_) h
  · exact (this x y).mp
  · exact (this x y).mpr

theorem reach_mono {E E' : List (BVert n × BVert n × ℝ)} (hE : ∀ e ∈ E, e ∈ E')
    {a b u v : BVert n} (h : Reach E a b u v) : Reach E' a b u v := by
  refine reach_of_imp (fun x y hxy => ⟨?_, hxy.2⟩) h
  obtain ⟨w, h | h⟩ := hxy.1
  · exact ⟨w, Or.inl (hE _ h)⟩
  · exact ⟨w, Or.inr (hE _ h)⟩

/- A walk avoiding `a b` stays inside any vertex set that every other edge either lies in or
misses. -/
theorem reach_preserves {E : List (BVert n × BVert n × ℝ)} {a b : BVert n} {P : BVert n → Prop}
    (hP : ∀ u v, AdjAvoid E a b u v → (P u ↔ P v)) {u v : BVert n} (h : Reach E a b u v) :
    P u ↔ P v := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hst ih => exact ih.trans (hP _ _ hst)

/-! ### Vertices of a rooted subtree -/

/- The vertices of a rooted subtree whose position is `pre`. -/
def vertsAt (pre : List Bool) : RTree (Fin n) → List (BVert n)
  | .leaf i => [.inl i]
  | .node _ l _ r => .inr pre :: (vertsAt (pre ++ [false]) l ++ vertsAt (pre ++ [true]) r)

theorem rootVert_mem_vertsAt (pre : List Bool) (t : RTree (Fin n)) :
    rootVert pre t ∈ vertsAt pre t := by
  cases t <;> simp [rootVert, vertsAt]

theorem inl_mem_vertsAt {pre : List Bool} {t : RTree (Fin n)} {i : Fin n} :
    Sum.inl i ∈ vertsAt pre t ↔ i ∈ rlabels t := by
  induction t generalizing pre with
  | leaf j => simp [vertsAt, rlabels, RTree.leaves]
  | node a l b r ihl ihr =>
    have hl : i ∈ rlabels (RTree.node a l b r) ↔ i ∈ rlabels l ∨ i ∈ rlabels r := by
      rw [rlabels, leaves_node_map_fst, List.mem_append]
    rw [hl]
    simp only [vertsAt, List.mem_cons, reduceCtorEq, false_or, List.mem_append, ihl, ihr]

theorem prefix_of_inr_mem_vertsAt {pre q : List Bool} {t : RTree (Fin n)}
    (h : Sum.inr q ∈ vertsAt pre t) : pre <+: q := by
  induction t generalizing pre with
  | leaf j => simp [vertsAt] at h
  | node a l b r ihl ihr =>
    simp only [vertsAt, List.mem_cons, Sum.inr.injEq, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.prefix_refl _
    · exact (List.prefix_append _ _).trans (ihl h)
    · exact (List.prefix_append _ _).trans (ihr h)

theorem edge_mem_vertsAt {pre : List Bool} {t : RTree (Fin n)} {e : BVert n × BVert n × ℝ}
    (he : e ∈ rEdgesAt pre t) : e.1 ∈ vertsAt pre t ∧ e.2.1 ∈ vertsAt pre t := by
  induction t generalizing pre with
  | leaf j => simp [rEdgesAt] at he
  | node a l b r ihl ihr =>
    simp only [rEdgesAt, List.mem_cons, List.mem_append] at he
    simp only [vertsAt, List.mem_cons, List.mem_append]
    rcases he with rfl | rfl | he | he
    · exact ⟨Or.inl rfl, Or.inr (Or.inl (rootVert_mem_vertsAt _ _))⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr (rootVert_mem_vertsAt _ _))⟩
    · exact ⟨Or.inr (Or.inl (ihl he).1), Or.inr (Or.inl (ihl he).2)⟩
    · exact ⟨Or.inr (Or.inr (ihr he).1), Or.inr (Or.inr (ihr he).2)⟩

/- Every vertex of a rooted subtree is reached from its root along its own edges. -/
theorem reach_root_vertsAt {pre : List Bool} {t : RTree (Fin n)} {a b : BVert n}
    (hab : ∀ e ∈ rEdgesAt pre t, ¬((e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a)))
    {v : BVert n} (hv : v ∈ vertsAt pre t) : Reach (rEdgesAt pre t) a b (rootVert pre t) v := by
  induction t generalizing pre with
  | leaf j =>
    simp only [vertsAt, List.mem_singleton] at hv
    subst hv; exact Relation.ReflTransGen.refl
  | node x l y r ihl ihr =>
    simp only [vertsAt, List.mem_cons, List.mem_append] at hv
    have hsubl : ∀ e ∈ rEdgesAt (pre ++ [false]) l, e ∈ rEdgesAt pre (.node x l y r) := by
      intro e he; simp [rEdgesAt, he]
    have hsubr : ∀ e ∈ rEdgesAt (pre ++ [true]) r, e ∈ rEdgesAt pre (.node x l y r) := by
      intro e he; simp [rEdgesAt, he]
    have hab' := hab
    simp only [rEdgesAt, List.mem_cons, List.mem_append] at hab'
    rcases hv with rfl | hv | hv
    · exact Relation.ReflTransGen.refl
    · have h1 : AdjAvoid (rEdgesAt pre (.node x l y r)) a b (rootVert pre (.node x l y r))
          (rootVert (pre ++ [false]) l) :=
        ⟨⟨x, Or.inl (by simp [rEdgesAt, rootVert])⟩, hab' _ (Or.inl rfl)⟩
      exact Relation.ReflTransGen.head h1 (reach_mono hsubl
        (ihl (fun e he => hab' e (Or.inr (Or.inr (Or.inl he)))) hv))
    · have h1 : AdjAvoid (rEdgesAt pre (.node x l y r)) a b (rootVert pre (.node x l y r))
          (rootVert (pre ++ [true]) r) :=
        ⟨⟨y, Or.inl (by simp [rEdgesAt, rootVert])⟩, hab' _ (Or.inr (Or.inl rfl))⟩
      exact Relation.ReflTransGen.head h1 (reach_mono hsubr
        (ihr (fun e he => hab' e (Or.inr (Or.inr (Or.inr he)))) hv))

/- With distinct labels, the vertices of the two children of a node, and the node itself, are
pairwise distinct. -/
theorem vertsAt_disjoint {pre : List Bool} {a b : ℝ} {l r : RTree (Fin n)}
    (hnd : (rlabels (.node a l b r)).Nodup) {v : BVert n} (hl : v ∈ vertsAt (pre ++ [false]) l)
    (hr : v ∈ vertsAt (pre ++ [true]) r) : False := by
  rcases v with i | q
  · rw [inl_mem_vertsAt] at hl hr
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd
    exact hnd.2.2 _ hl _ hr rfl
  · have h1 := prefix_of_inr_mem_vertsAt hl
    have h2 := prefix_of_inr_mem_vertsAt hr
    obtain ⟨u, rfl⟩ := h1
    obtain ⟨w, hw⟩ := h2
    simp only [List.append_assoc, List.singleton_append] at hw
    have := List.append_cancel_left hw
    simp at this

theorem inr_self_not_mem_child {pre : List Bool} {c : Bool} {t : RTree (Fin n)} :
    Sum.inr pre ∉ vertsAt (pre ++ [c]) t := by
  intro h
  have := (prefix_of_inr_mem_vertsAt h).length_le
  simp at this

/-! ### Child positions -/

/- `ChildAt pre t p c s`: in the rooted subtree `t` at position `pre`, the internal vertex at
position `p` has the child subtree `s` at position `c`. -/
inductive ChildAt : List Bool → RTree (Fin n) → List Bool → List Bool → RTree (Fin n) → Prop
  | hereL {pre : List Bool} {a b : ℝ} {l r : RTree (Fin n)} :
      ChildAt pre (.node a l b r) pre (pre ++ [false]) l
  | hereR {pre : List Bool} {a b : ℝ} {l r : RTree (Fin n)} :
      ChildAt pre (.node a l b r) pre (pre ++ [true]) r
  | left {pre p c : List Bool} {a b : ℝ} {l r s : RTree (Fin n)} :
      ChildAt (pre ++ [false]) l p c s → ChildAt pre (.node a l b r) p c s
  | right {pre p c : List Bool} {a b : ℝ} {l r s : RTree (Fin n)} :
      ChildAt (pre ++ [true]) r p c s → ChildAt pre (.node a l b r) p c s

/- The edges of a rooted subtree correspond, in order, to its recorded sides: each edge joins
an internal vertex to the root of a child subtree, whose leaf set is the recorded side, and has
the recorded length. -/
theorem forall₂_rEdgesAt (pre : List Bool) (t : RTree (Fin n)) :
    List.Forall₂ (fun e s => ∃ p c s', ChildAt pre t p c s' ∧
      e = (.inr p, rootVert c s', s.2) ∧ s.1 = rtreeLeafset s')
      (rEdgesAt pre t) (rtreeEdges t) := by
  induction t generalizing pre with
  | leaf j => simp [rEdgesAt, rtreeEdges]
  | node a l b r ihl ihr =>
    simp only [rEdgesAt, rtreeEdges]
    refine List.Forall₂.cons ⟨pre, _, l, ChildAt.hereL, rfl, rfl⟩
      (List.Forall₂.cons ⟨pre, _, r, ChildAt.hereR, rfl, rfl⟩ ?_)
    refine List.rel_append (ihl _ |>.imp ?_) (ihr _ |>.imp ?_)
    · rintro e s ⟨p, c, s', h, h1, h2⟩; exact ⟨p, c, s', ChildAt.left h, h1, h2⟩
    · rintro e s ⟨p, c, s', h, h1, h2⟩; exact ⟨p, c, s', ChildAt.right h, h1, h2⟩

theorem ChildAt.vertsAt_subset {pre p c : List Bool} {t s : RTree (Fin n)}
    (h : ChildAt pre t p c s) : ∀ v ∈ vertsAt c s, v ∈ vertsAt pre t := by
  induction h with
  | hereL => intro v hv; simp [vertsAt, hv]
  | hereR => intro v hv; simp [vertsAt, hv]
  | left _ ih => intro v hv; simp [vertsAt, ih v hv]
  | right _ ih => intro v hv; simp [vertsAt, ih v hv]

theorem ChildAt.edges_subset {pre p c : List Bool} {t s : RTree (Fin n)}
    (h : ChildAt pre t p c s) : ∀ e ∈ rEdgesAt c s, e ∈ rEdgesAt pre t := by
  induction h with
  | hereL => intro e he; simp [rEdgesAt, he]
  | hereR => intro e he; simp [rEdgesAt, he]
  | left _ ih => intro e he; simp [rEdgesAt, ih e he]
  | right _ ih => intro e he; simp [rEdgesAt, ih e he]

theorem ChildAt.prefix {pre p c : List Bool} {t s : RTree (Fin n)} (h : ChildAt pre t p c s) :
    pre <+: p ∧ ∃ x : Bool, c = p ++ [x] := by
  induction h with
  | hereL => exact ⟨List.prefix_refl _, false, rfl⟩
  | hereR => exact ⟨List.prefix_refl _, true, rfl⟩
  | left _ ih => exact ⟨(List.prefix_append _ _).trans ih.1, ih.2⟩
  | right _ ih => exact ⟨(List.prefix_append _ _).trans ih.1, ih.2⟩

theorem ChildAt.nodup {pre p c : List Bool} {t s : RTree (Fin n)} (h : ChildAt pre t p c s)
    (hnd : (rlabels t).Nodup) : (rlabels s).Nodup := by
  induction h with
  | hereL =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact hnd.1
  | hereR =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact hnd.2.1
  | left _ ih =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact ih hnd.1
  | right _ ih =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact ih hnd.2.1

theorem ChildAt.inr_parent_not_mem {pre p c : List Bool} {t s : RTree (Fin n)}
    (h : ChildAt pre t p c s) : Sum.inr p ∉ vertsAt c s := by
  obtain ⟨-, x, rfl⟩ := h.prefix
  exact inr_self_not_mem_child

theorem ChildAt.inr_parent_mem {pre p c : List Bool} {t s : RTree (Fin n)}
    (h : ChildAt pre t p c s) : Sum.inr p ∈ vertsAt pre t := by
  induction h with
  | hereL => simp [vertsAt]
  | hereR => simp [vertsAt]
  | left _ ih => simp [vertsAt, ih]
  | right _ ih => simp [vertsAt, ih]

/- **Separation.** Every edge of a rooted subtree other than the edge from `p` to the child
`s` at `c` has both endpoints among the vertices of `s` or neither. -/
theorem ChildAt.separates {pre p c : List Bool} {t s : RTree (Fin n)} (h : ChildAt pre t p c s)
    (hnd : (rlabels t).Nodup) {e : BVert n × BVert n × ℝ} (he : e ∈ rEdgesAt pre t)
    (hne : ¬((e.1 = .inr p ∧ e.2.1 = rootVert c s) ∨ (e.1 = rootVert c s ∧ e.2.1 = .inr p))) :
    (e.1 ∈ vertsAt c s ↔ e.2.1 ∈ vertsAt c s) := by
  induction h with
  | hereL =>
    rename_i pre' a b l r
    simp only [rEdgesAt, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hne
    · simp only
      exact iff_of_false inr_self_not_mem_child
        (fun h' => vertsAt_disjoint hnd h' (rootVert_mem_vertsAt _ _))
    · exact iff_of_true (edge_mem_vertsAt he).1 (edge_mem_vertsAt he).2
    · exact iff_of_false (fun h' => vertsAt_disjoint hnd h' (edge_mem_vertsAt he).1)
        (fun h' => vertsAt_disjoint hnd h' (edge_mem_vertsAt he).2)
  | hereR =>
    rename_i pre' a b l r
    simp only [rEdgesAt, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · simp only
      exact iff_of_false inr_self_not_mem_child
        (fun h' => vertsAt_disjoint hnd (rootVert_mem_vertsAt _ _) h')
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hne
    · exact iff_of_false (fun h' => vertsAt_disjoint hnd (edge_mem_vertsAt he).1 h')
        (fun h' => vertsAt_disjoint hnd (edge_mem_vertsAt he).2 h')
    · exact iff_of_true (edge_mem_vertsAt he).1 (edge_mem_vertsAt he).2
  | left hc ih =>
    rename_i pre' p' c' a b l r s'
    have hndl : (rlabels l).Nodup := by
      rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact hnd.1
    have hsub := hc.vertsAt_subset
    simp only [rEdgesAt, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · simp only
      refine iff_of_false (fun h' => inr_self_not_mem_child (hsub _ h')) (fun h' => ?_)
      -- the root of `l` is an internal vertex strictly above `c`
      obtain ⟨hpre, x, rfl⟩ := hc.prefix
      cases l with
      | leaf j => cases hc
      | node a' l' b' r' =>
        have := (prefix_of_inr_mem_vertsAt h').length_le
        have := hpre.length_le
        simp at *; omega
    · simp only
      exact iff_of_false (fun h' => inr_self_not_mem_child (hsub _ h'))
        (fun h' => vertsAt_disjoint hnd (hsub _ h') (rootVert_mem_vertsAt _ _))
    · exact ih hndl he hne
    · exact iff_of_false (fun h' => vertsAt_disjoint hnd (hsub _ h') (edge_mem_vertsAt he).1)
        (fun h' => vertsAt_disjoint hnd (hsub _ h') (edge_mem_vertsAt he).2)
  | right hc ih =>
    rename_i pre' p' c' a b l r s'
    have hndr : (rlabels r).Nodup := by
      rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact hnd.2.1
    have hsub := hc.vertsAt_subset
    simp only [rEdgesAt, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · simp only
      exact iff_of_false (fun h' => inr_self_not_mem_child (hsub _ h'))
        (fun h' => vertsAt_disjoint hnd (rootVert_mem_vertsAt _ _) (hsub _ h'))
    · simp only
      refine iff_of_false (fun h' => inr_self_not_mem_child (hsub _ h')) (fun h' => ?_)
      obtain ⟨hpre, x, rfl⟩ := hc.prefix
      cases r with
      | leaf j => cases hc
      | node a' l' b' r' =>
        have := (prefix_of_inr_mem_vertsAt h').length_le
        have := hpre.length_le
        simp at *; omega
    · exact iff_of_false (fun h' => vertsAt_disjoint hnd (edge_mem_vertsAt he).1 (hsub _ h'))
        (fun h' => vertsAt_disjoint hnd (edge_mem_vertsAt he).2 (hsub _ h'))
    · exact ih hndr he hne

theorem ChildAt.root_not_mem {pre p c : List Bool} {t s : RTree (Fin n)}
    (h : ChildAt pre t p c s) : rootVert pre t ∉ vertsAt c s := by
  obtain ⟨hpre, x, rfl⟩ := h.prefix
  cases t with
  | leaf j => cases h
  | node a l b r =>
    intro h'
    have h1 := (prefix_of_inr_mem_vertsAt h').length_le
    have h2 := hpre.length_le
    simp at h1; omega

theorem ChildAt.rootVert_mem {pre p c : List Bool} {t s : RTree (Fin n)}
    (h : ChildAt pre t p c s) : rootVert c s ∈ vertsAt pre t :=
  h.vertsAt_subset _ (rootVert_mem_vertsAt _ _)

/- **Connectivity of the rest.** Every vertex of a rooted subtree outside the child subtree `s`
is reached from the root without the edge from `p` to `s`. -/
theorem ChildAt.reach_compl {pre p c : List Bool} {t s : RTree (Fin n)} (h : ChildAt pre t p c s)
    (hnd : (rlabels t).Nodup) {v : BVert n} (hv : v ∈ vertsAt pre t) (hvs : v ∉ vertsAt c s) :
    Reach (rEdgesAt pre t) (.inr p) (rootVert c s) (rootVert pre t) v := by
  induction h with
  | hereL =>
    rename_i pre' a b l r
    have hndr : (rlabels r).Nodup := by
      rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact hnd.2.1
    simp only [vertsAt, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact Relation.ReflTransGen.refl
    · exact absurd hv hvs
    · have h1 : AdjAvoid (rEdgesAt pre' (.node a l b r)) (.inr pre') (rootVert (pre' ++ [false]) l)
          (rootVert pre' (.node a l b r)) (rootVert (pre' ++ [true]) r) := by
        refine ⟨⟨b, Or.inl (by simp [rEdgesAt, rootVert])⟩, ?_⟩
        rintro (⟨-, h'⟩ | ⟨-, h'⟩)
        · exact vertsAt_disjoint hnd (rootVert_mem_vertsAt _ _) (h' ▸ rootVert_mem_vertsAt _ _)
        · exact inr_self_not_mem_child (h' ▸ rootVert_mem_vertsAt _ _)
      refine Relation.ReflTransGen.head h1
        (reach_mono (E := rEdgesAt (pre' ++ [true]) r) (fun e he => by simp [rEdgesAt, he]) ?_)
      refine reach_root_vertsAt (fun e he => ?_) hv
      rintro (⟨h', -⟩ | ⟨h', -⟩)
      · exact inr_self_not_mem_child (h' ▸ (edge_mem_vertsAt he).1)
      · exact vertsAt_disjoint hnd (rootVert_mem_vertsAt _ _) (h' ▸ (edge_mem_vertsAt he).1)
  | hereR =>
    rename_i pre' a b l r
    simp only [vertsAt, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact Relation.ReflTransGen.refl
    · have h1 : AdjAvoid (rEdgesAt pre' (.node a l b r)) (.inr pre') (rootVert (pre' ++ [true]) r)
          (rootVert pre' (.node a l b r)) (rootVert (pre' ++ [false]) l) := by
        refine ⟨⟨a, Or.inl (by simp [rEdgesAt, rootVert])⟩, ?_⟩
        rintro (⟨-, h'⟩ | ⟨-, h'⟩)
        · exact vertsAt_disjoint hnd (h' ▸ rootVert_mem_vertsAt _ _) (rootVert_mem_vertsAt _ _)
        · exact inr_self_not_mem_child (h' ▸ rootVert_mem_vertsAt _ _)
      refine Relation.ReflTransGen.head h1
        (reach_mono (E := rEdgesAt (pre' ++ [false]) l) (fun e he => by simp [rEdgesAt, he]) ?_)
      refine reach_root_vertsAt (fun e he => ?_) hv
      rintro (⟨h', -⟩ | ⟨h', -⟩)
      · exact inr_self_not_mem_child (h' ▸ (edge_mem_vertsAt he).1)
      · exact vertsAt_disjoint hnd (h' ▸ (edge_mem_vertsAt he).1) (rootVert_mem_vertsAt _ _)
    · exact absurd hv hvs
  | left hc ih =>
    rename_i pre' p' c' a b l r s'
    have hndl : (rlabels l).Nodup := by
      rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact hnd.1
    have hpl := hc.inr_parent_mem
    have hrl := hc.rootVert_mem
    -- the pair to avoid lies inside `l`
    have hpre_ne : Sum.inr pre' ≠ (Sum.inr p' : BVert n) := fun h' =>
      inr_self_not_mem_child (h' ▸ hpl)
    have hpre_ne' : Sum.inr pre' ≠ rootVert c' s' := fun h' => inr_self_not_mem_child (h' ▸ hrl)
    simp only [vertsAt, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact Relation.ReflTransGen.refl
    · have h1 : AdjAvoid (rEdgesAt pre' (.node a l b r)) (.inr p') (rootVert c' s')
          (rootVert pre' (.node a l b r)) (rootVert (pre' ++ [false]) l) := by
        refine ⟨⟨a, Or.inl (by simp [rEdgesAt, rootVert])⟩, ?_⟩
        rintro (⟨h', -⟩ | ⟨h', -⟩)
        · exact hpre_ne (by simpa [rootVert] using h')
        · exact hpre_ne' (by simpa [rootVert] using h')
      exact Relation.ReflTransGen.head h1
        (reach_mono (E := rEdgesAt (pre' ++ [false]) l) (fun e he => by simp [rEdgesAt, he])
          (ih hndl hv hvs))
    · have h1 : AdjAvoid (rEdgesAt pre' (.node a l b r)) (.inr p') (rootVert c' s')
          (rootVert pre' (.node a l b r)) (rootVert (pre' ++ [true]) r) := by
        refine ⟨⟨b, Or.inl (by simp [rEdgesAt, rootVert])⟩, ?_⟩
        rintro (⟨h', -⟩ | ⟨h', -⟩)
        · exact hpre_ne (by simpa [rootVert] using h')
        · exact hpre_ne' (by simpa [rootVert] using h')
      refine Relation.ReflTransGen.head h1
        (reach_mono (E := rEdgesAt (pre' ++ [true]) r) (fun e he => by simp [rEdgesAt, he]) ?_)
      refine reach_root_vertsAt (fun e he => ?_) hv
      rintro (⟨h', -⟩ | ⟨h', -⟩)
      · exact vertsAt_disjoint hnd hpl (h' ▸ (edge_mem_vertsAt he).1)
      · exact vertsAt_disjoint hnd hrl (h' ▸ (edge_mem_vertsAt he).1)
  | right hc ih =>
    rename_i pre' p' c' a b l r s'
    have hndr : (rlabels r).Nodup := by
      rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd; exact hnd.2.1
    have hpr := hc.inr_parent_mem
    have hrr := hc.rootVert_mem
    have hpre_ne : Sum.inr pre' ≠ (Sum.inr p' : BVert n) := fun h' =>
      inr_self_not_mem_child (h' ▸ hpr)
    have hpre_ne' : Sum.inr pre' ≠ rootVert c' s' := fun h' => inr_self_not_mem_child (h' ▸ hrr)
    simp only [vertsAt, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact Relation.ReflTransGen.refl
    · have h1 : AdjAvoid (rEdgesAt pre' (.node a l b r)) (.inr p') (rootVert c' s')
          (rootVert pre' (.node a l b r)) (rootVert (pre' ++ [false]) l) := by
        refine ⟨⟨a, Or.inl (by simp [rEdgesAt, rootVert])⟩, ?_⟩
        rintro (⟨h', -⟩ | ⟨h', -⟩)
        · exact hpre_ne (by simpa [rootVert] using h')
        · exact hpre_ne' (by simpa [rootVert] using h')
      refine Relation.ReflTransGen.head h1
        (reach_mono (E := rEdgesAt (pre' ++ [false]) l) (fun e he => by simp [rEdgesAt, he]) ?_)
      refine reach_root_vertsAt (fun e he => ?_) hv
      rintro (⟨h', -⟩ | ⟨h', -⟩)
      · exact vertsAt_disjoint hnd (h' ▸ (edge_mem_vertsAt he).1) hpr
      · exact vertsAt_disjoint hnd (h' ▸ (edge_mem_vertsAt he).1) hrr
    · have h1 : AdjAvoid (rEdgesAt pre' (.node a l b r)) (.inr p') (rootVert c' s')
          (rootVert pre' (.node a l b r)) (rootVert (pre' ++ [true]) r) := by
        refine ⟨⟨b, Or.inl (by simp [rEdgesAt, rootVert])⟩, ?_⟩
        rintro (⟨h', -⟩ | ⟨h', -⟩)
        · exact hpre_ne (by simpa [rootVert] using h')
        · exact hpre_ne' (by simpa [rootVert] using h')
      exact Relation.ReflTransGen.head h1
        (reach_mono (E := rEdgesAt (pre' ++ [true]) r) (fun e he => by simp [rEdgesAt, he])
          (ih hndr hv hvs))

/-! ### Two sides joined by a root edge -/

section TwoSides

variable {pre pre' : List Bool} {t o : RTree (Fin n)} {E : List (BVert n × BVert n × ℝ)}

/- The hypotheses on an edge list made of the edges of `t` at `pre`, those of `o` at `pre'`,
and one edge joining their roots. -/
structure TwoSides (pre pre' : List Bool) (t o : RTree (Fin n))
    (E : List (BVert n × BVert n × ℝ)) : Prop where
  cover : ∀ e ∈ E, e ∈ rEdgesAt pre t ∨ e ∈ rEdgesAt pre' o ∨
    (e.1 = rootVert pre t ∧ e.2.1 = rootVert pre' o) ∨
    (e.1 = rootVert pre' o ∧ e.2.1 = rootVert pre t)
  sub_t : ∀ e ∈ rEdgesAt pre t, e ∈ E
  sub_o : ∀ e ∈ rEdgesAt pre' o, e ∈ E
  root : Adj E (rootVert pre t) (rootVert pre' o)
  disj : ∀ v, v ∈ vertsAt pre t → v ∈ vertsAt pre' o → False
  nd_t : (rlabels t).Nodup
  nd_o : (rlabels o).Nodup

theorem realize_adjAvoid {a b u v : BVert n} (huv : AdjAvoid E a b u v) :
    ∃ e ∈ E, ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)) ∧
      ¬((e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a)) := by
  obtain ⟨⟨w, hw | hw⟩, hne⟩ := huv
  · exact ⟨_, hw, Or.inl ⟨rfl, rfl⟩, by simpa using hne⟩
  · exact ⟨_, hw, Or.inr ⟨rfl, rfl⟩, by simp only; tauto⟩

/- The edges inside one side: two vertices of the two sides are joined avoiding the edge from
`p` to the child subtree `s` exactly when both or neither lie in `s`. -/
theorem TwoSides.reach_child_iff (h : TwoSides pre pre' t o E) {p c : List Bool}
    {s : RTree (Fin n)} (hc : ChildAt pre t p c s) {u v : BVert n}
    (hu : u ∈ vertsAt pre t ∨ u ∈ vertsAt pre' o) (hv : v ∈ vertsAt pre t ∨ v ∈ vertsAt pre' o) :
    Reach E (.inr p) (rootVert c s) u v ↔ (u ∈ vertsAt c s ↔ v ∈ vertsAt c s) := by
  have hsub := hc.vertsAt_subset
  have hpm := hc.inr_parent_mem
  have hrm := hc.rootVert_mem
  constructor
  · intro hr
    refine reach_preserves (fun x y hxy => ?_) hr
    obtain ⟨e, heE, hxy', hne⟩ := realize_adjAvoid hxy
    have key : (e.1 ∈ vertsAt c s ↔ e.2.1 ∈ vertsAt c s) := by
      rcases h.cover e heE with he | he | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hc.separates h.nd_t he hne
      · exact iff_of_false (fun h' => h.disj _ (hsub _ h') (edge_mem_vertsAt he).1)
          (fun h' => h.disj _ (hsub _ h') (edge_mem_vertsAt he).2)
      · rw [h1, h2]
        exact iff_of_false hc.root_not_mem
          (fun h' => h.disj _ (hsub _ h') (rootVert_mem_vertsAt _ _))
      · rw [h1, h2]
        exact iff_of_false (fun h' => h.disj _ (hsub _ h') (rootVert_mem_vertsAt _ _))
          hc.root_not_mem
    rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key
    · exact key.symm
  · intro hiff
    -- edges of `s` avoid the pair
    have hs_ok : ∀ e ∈ rEdgesAt c s,
        ¬((e.1 = .inr p ∧ e.2.1 = rootVert c s) ∨ (e.1 = rootVert c s ∧ e.2.1 = .inr p)) := by
      intro e he
      rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact hc.inr_parent_not_mem (h1 ▸ (edge_mem_vertsAt he).1)
      · exact hc.inr_parent_not_mem (h2 ▸ (edge_mem_vertsAt he).2)
    have hmono_s : ∀ e ∈ rEdgesAt c s, e ∈ E := fun e he => h.sub_t _ (hc.edges_subset _ he)
    -- the edges of `o` avoid the pair
    have ho_ok : ∀ e ∈ rEdgesAt pre' o,
        ¬((e.1 = .inr p ∧ e.2.1 = rootVert c s) ∨ (e.1 = rootVert c s ∧ e.2.1 = .inr p)) := by
      intro e he
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact h.disj _ hpm (h1 ▸ (edge_mem_vertsAt he).1)
      · exact h.disj _ hrm (h1 ▸ (edge_mem_vertsAt he).1)
    -- everything outside `s` reaches the root of `t`
    have hout : ∀ x, (x ∈ vertsAt pre t ∨ x ∈ vertsAt pre' o) → x ∉ vertsAt c s →
        Reach E (.inr p) (rootVert c s) (rootVert pre t) x := by
      intro x hx hxs
      rcases hx with hx | hx
      · exact reach_mono h.sub_t (hc.reach_compl h.nd_t hx hxs)
      · have hstep : AdjAvoid E (.inr p) (rootVert c s) (rootVert pre t) (rootVert pre' o) := by
          refine ⟨h.root, ?_⟩
          rintro (⟨-, h2⟩ | ⟨-, h2⟩)
          · exact h.disj _ hrm (h2 ▸ rootVert_mem_vertsAt _ _)
          · exact h.disj _ hpm (h2 ▸ rootVert_mem_vertsAt _ _)
        exact Relation.ReflTransGen.head hstep (reach_mono h.sub_o (reach_root_vertsAt ho_ok hx))
    by_cases hus : u ∈ vertsAt c s
    · have hvs : v ∈ vertsAt c s := hiff.mp hus
      exact (reach_symm (reach_mono hmono_s (reach_root_vertsAt hs_ok hus))).trans
        (reach_mono hmono_s (reach_root_vertsAt hs_ok hvs))
    · have hvs : v ∉ vertsAt c s := fun h' => hus (hiff.mpr h')
      exact (reach_symm (hout u hu hus)).trans (hout v hv hvs)

/- The root edge: two vertices of the two sides are joined avoiding it exactly when both or
neither lie in `t`. -/
theorem TwoSides.reach_root_iff (h : TwoSides pre pre' t o E) {u v : BVert n}
    (hu : u ∈ vertsAt pre t ∨ u ∈ vertsAt pre' o) (hv : v ∈ vertsAt pre t ∨ v ∈ vertsAt pre' o) :
    Reach E (rootVert pre t) (rootVert pre' o) u v ↔ (u ∈ vertsAt pre t ↔ v ∈ vertsAt pre t) := by
  constructor
  · intro hr
    refine reach_preserves (fun x y hxy => ?_) hr
    obtain ⟨e, heE, hxy', hne⟩ := realize_adjAvoid hxy
    have key : (e.1 ∈ vertsAt pre t ↔ e.2.1 ∈ vertsAt pre t) := by
      rcases h.cover e heE with he | he | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_true (edge_mem_vertsAt he).1 (edge_mem_vertsAt he).2
      · exact iff_of_false (fun h' => h.disj _ h' (edge_mem_vertsAt he).1)
          (fun h' => h.disj _ h' (edge_mem_vertsAt he).2)
      · exact absurd (Or.inl ⟨h1, h2⟩) hne
      · exact absurd (Or.inr ⟨h1, h2⟩) hne
    rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key
    · exact key.symm
  · intro hiff
    have ht_ok : ∀ e ∈ rEdgesAt pre t,
        ¬((e.1 = rootVert pre t ∧ e.2.1 = rootVert pre' o) ∨
          (e.1 = rootVert pre' o ∧ e.2.1 = rootVert pre t)) := by
      intro e he
      rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · exact h.disj _ (edge_mem_vertsAt he).2 (h2 ▸ rootVert_mem_vertsAt _ _)
      · exact h.disj _ (edge_mem_vertsAt he).1 (h1 ▸ rootVert_mem_vertsAt _ _)
    have ho_ok : ∀ e ∈ rEdgesAt pre' o,
        ¬((e.1 = rootVert pre t ∧ e.2.1 = rootVert pre' o) ∨
          (e.1 = rootVert pre' o ∧ e.2.1 = rootVert pre t)) := by
      intro e he
      rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact h.disj _ (h1 ▸ rootVert_mem_vertsAt _ _) (edge_mem_vertsAt he).1
      · exact h.disj _ (h2 ▸ rootVert_mem_vertsAt _ _) (edge_mem_vertsAt he).2
    by_cases hut : u ∈ vertsAt pre t
    · have hvt : v ∈ vertsAt pre t := hiff.mp hut
      exact (reach_symm (reach_mono h.sub_t (reach_root_vertsAt ht_ok hut))).trans
        (reach_mono h.sub_t (reach_root_vertsAt ht_ok hvt))
    · have hvt : v ∉ vertsAt pre t := fun h' => hut (hiff.mpr h')
      have huo : u ∈ vertsAt pre' o := hu.resolve_left hut
      have hvo : v ∈ vertsAt pre' o := hv.resolve_left hvt
      exact (reach_symm (reach_mono h.sub_o (reach_root_vertsAt ho_ok huo))).trans
        (reach_mono h.sub_o (reach_root_vertsAt ho_ok hvo))

end TwoSides

theorem twoSides_left {T : UTree (Fin n)} (hnd : T.labels.Nodup) :
    TwoSides [false] [true] T.left T.right (uEdgesG T) := by
  have hnd' := hnd
  rw [labels_eq, List.nodup_append] at hnd'
  refine ⟨fun e he => ?_, fun e he => by simp [uEdgesG, he], fun e he => by simp [uEdgesG, he],
    ⟨T.len, Or.inl (by simp [uEdgesG])⟩, fun v hl hr => ?_, hnd'.1, hnd'.2.1⟩
  · simp only [uEdgesG, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · rcases v with i | q
    · rw [inl_mem_vertsAt] at hl hr
      exact hnd'.2.2 _ hl _ hr rfl
    · have h1 := prefix_of_inr_mem_vertsAt hl
      have h2 := prefix_of_inr_mem_vertsAt hr
      obtain ⟨u, rfl⟩ := h1
      obtain ⟨w, hw⟩ := h2
      simp at hw

theorem twoSides_right {T : UTree (Fin n)} (hnd : T.labels.Nodup) :
    TwoSides [true] [false] T.right T.left (uEdgesG T) := by
  have h := twoSides_left hnd
  refine ⟨fun e he => ?_, h.sub_o, h.sub_t, adj_symm h.root, fun v hr hl => h.disj v hl hr,
    h.nd_o, h.nd_t⟩
  rcases h.cover e he with h1 | h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inr h1))
  · exact Or.inr (Or.inr (Or.inl h1))

theorem inl_mem_uverts {T : UTree (Fin n)} {i : Fin n} (hi : i ∈ T.labels) :
    Sum.inl i ∈ vertsAt [false] T.left ∨ Sum.inl i ∈ vertsAt [true] T.right := by
  rw [inl_mem_vertsAt, inl_mem_vertsAt]
  rw [labels_eq, List.mem_append] at hi
  exact hi

/- **Edges and sides.** For an unrooted tree with distinct labels, the edges of its graph
correspond, in order, to its recorded sides: each edge has the recorded length, and two labels
are joined by a walk avoiding the edge exactly when they lie on the same side. -/
theorem forall₂_uEdgesG {T : UTree (Fin n)} (hnd : T.labels.Nodup) :
    List.Forall₂ (fun e s => e.2.2 = s.2 ∧ ∀ i j : Fin n, i ∈ T.labels → j ∈ T.labels →
      (Reach (uEdgesG T) e.1 e.2.1 (.inl i) (.inl j) ↔ (i ∈ s.1 ↔ j ∈ s.1)))
      (uEdgesG T) (utreeEdges T) := by
  have hL := twoSides_left hnd
  have hR := twoSides_right hnd
  change List.Forall₂ (fun e s => e.2.2 = s.2 ∧ ∀ i j : Fin n, i ∈ T.labels → j ∈ T.labels →
      (Reach (uEdgesG T) e.1 e.2.1 (.inl i) (.inl j) ↔ (i ∈ s.1 ↔ j ∈ s.1)))
    ((rootVert [false] T.left, rootVert [true] T.right, T.len) ::
      (rEdgesAt [false] T.left ++ rEdgesAt [true] T.right))
    ((rtreeLeafset T.left, T.len) :: (rtreeEdges T.left ++ rtreeEdges T.right))
  refine List.Forall₂.cons ⟨rfl, fun i j hi hj => ?_⟩ (List.rel_append ?_ ?_)
  · dsimp only
    rw [hL.reach_root_iff (inl_mem_uverts hi) (inl_mem_uverts hj), inl_mem_vertsAt,
      inl_mem_vertsAt, mem_rtreeLeafset, mem_rtreeLeafset]
  · refine (forall₂_rEdgesAt [false] T.left).imp ?_
    rintro e s ⟨p, c, s', hc, rfl, hs⟩
    refine ⟨rfl, fun i j hi hj => ?_⟩
    dsimp only
    rw [hL.reach_child_iff hc (inl_mem_uverts hi) (inl_mem_uverts hj), inl_mem_vertsAt,
      inl_mem_vertsAt, hs, mem_rtreeLeafset, mem_rtreeLeafset]
  · refine (forall₂_rEdgesAt [true] T.right).imp ?_
    rintro e s ⟨p, c, s', hc, rfl, hs⟩
    refine ⟨rfl, fun i j hi hj => ?_⟩
    have hi' := inl_mem_uverts (T := T) hi
    have hj' := inl_mem_uverts (T := T) hj
    dsimp only
    rw [hR.reach_child_iff hc hi'.symm hj'.symm, inl_mem_vertsAt, inl_mem_vertsAt, hs,
      mem_rtreeLeafset, mem_rtreeLeafset]

/-! ### Blow-up distance zero preserves sides -/

/- A vertex map that is injective on the vertices of `E` and sends each edge of `E` to an
edge of `E'` maps walks avoiding an edge to walks avoiding its image. -/
theorem reach_map {E E' : List (BVert n × BVert n × ℝ)} {φ : BVert n → BVert n}
    {D : Set (BVert n)} (hD : edgeVerts E ⊆ D) (hinj : Set.InjOn φ D)
    (hmap : ∀ e ∈ E, (φ e.1, φ e.2.1, e.2.2) ∈ E' ∨ (φ e.2.1, φ e.1, e.2.2) ∈ E')
    {a b : BVert n} (ha : a ∈ D) (hb : b ∈ D) {u v : BVert n} (h : Reach E a b u v) :
    Reach E' (φ a) (φ b) (φ u) (φ v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    rename_i x y _
    refine Relation.ReflTransGen.tail ih ⟨?_, ?_⟩
    · obtain ⟨⟨w, hw | hw⟩, -⟩ := hst
      · rcases hmap _ hw with h' | h'
        · exact ⟨w, Or.inl h'⟩
        · exact ⟨w, Or.inr h'⟩
      · rcases hmap _ hw with h' | h'
        · exact ⟨w, Or.inr h'⟩
        · exact ⟨w, Or.inl h'⟩
    · have hxD : x ∈ D := by
        obtain ⟨⟨w, hw | hw⟩, -⟩ := hst
        · exact hD ⟨_, hw, Or.inl rfl⟩
        · exact hD ⟨_, hw, Or.inr rfl⟩
      have hyD : y ∈ D := by
        obtain ⟨⟨w, hw | hw⟩, -⟩ := hst
        · exact hD ⟨_, hw, Or.inr rfl⟩
        · exact hD ⟨_, hw, Or.inl rfl⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hst.2 (Or.inl ⟨hinj hxD ha h1, hinj hyD hb h2⟩)
      · exact hst.2 (Or.inr ⟨hinj hxD hb h1, hinj hyD ha h2⟩)

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hr⟩ := ih hy; exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hr⟩ := ih hx; exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/- Two bipartitions of `L`, the second coarsening the first, coincide up to complement. -/
theorem eq_or_eq_sdiff_of_refines {X : Type*} [DecidableEq X] {L A A' : Finset X} (hA : A ⊆ L)
    (hA' : A' ⊆ L) (ha : A.Nonempty) (hb : (L \ A).Nonempty) (ha' : A'.Nonempty)
    (hb' : A' ≠ L) (href : ∀ i ∈ L, ∀ j ∈ L, (i ∈ A ↔ j ∈ A) → (i ∈ A' ↔ j ∈ A')) :
    A' = A ∨ A' = L \ A := by
  obtain ⟨a, haA⟩ := ha
  obtain ⟨b, hbL⟩ := hb
  obtain ⟨hbL, hbA⟩ := Finset.mem_sdiff.mp hbL
  have haL := hA haA
  -- every label of `A` is on `a`'s side, every other label on `b`'s side
  have hsideA : ∀ i ∈ L, i ∈ A → (i ∈ A' ↔ a ∈ A') := fun i hi hiA =>
    href i hi a haL (iff_of_true hiA haA)
  have hsideB : ∀ i ∈ L, i ∉ A → (i ∈ A' ↔ b ∈ A') := fun i hi hiA =>
    href i hi b hbL (iff_of_false hiA hbA)
  by_cases haA' : a ∈ A' <;> by_cases hbA' : b ∈ A'
  · exfalso; apply hb'
    refine Finset.Subset.antisymm hA' fun i hi => ?_
    by_cases hiA : i ∈ A
    · exact (hsideA i hi hiA).mpr haA'
    · exact (hsideB i hi hiA).mpr hbA'
  · left
    ext i
    constructor
    · intro hi
      by_contra hiA
      exact hbA' ((hsideB i (hA' hi) hiA).mp hi)
    · intro hiA; exact (hsideA i (hA hiA) hiA).mpr haA'
  · right
    ext i
    rw [Finset.mem_sdiff]
    constructor
    · intro hi
      refine ⟨hA' hi, fun hiA => haA' ((hsideA i (hA' hi) hiA).mp hi)⟩
    · rintro ⟨hi, hiA⟩; exact (hsideB i hi hiA).mpr hbA'
  · exfalso
    obtain ⟨i, hi⟩ := ha'
    by_cases hiA : i ∈ A
    · exact haA' ((hsideA i (hA' hi) hiA).mp hi)
    · exact hbA' ((hsideB i (hA' hi) hiA).mp hi)

/- **Blow-up distance zero keeps every side.** If all edges of `T₀` map into `T` as in a
`0`-blowup, every side of `T₀` is a side of `T`. -/
theorem sideSet_subset_of_blowupLE_zero {T₀ T : UTree (Fin n)} (hnd₀ : T₀.labels.Nodup)
    (hnd : T.labels.Nodup) (hL : labelSet T = labelSet T₀) (h : BlowupLE T₀ T 0) :
    sideSet T₀ ⊆ sideSet T := by
  obtain ⟨F, φ, hsub, hlen, hleaf, hinj, hmap⟩ := h
  have hF : F = uEdgesG T₀ := hsub.eq_of_length (by omega)
  subst hF
  intro S hS
  obtain ⟨s, hs, hSs⟩ := mem_sideSet.mp hS
  obtain ⟨e₀, he₀, hw₀, hR₀⟩ := forall₂_exists_left (forall₂_uEdgesG hnd₀) hs
  set L := labelSet T₀
  -- the image edge in `T` and its side
  have hD : edgeVerts (uEdgesG T₀) ⊆ Set.range Sum.inl ∪ edgeVerts (uEdgesG T₀) :=
    Set.subset_union_right
  have ha : e₀.1 ∈ Set.range Sum.inl ∪ edgeVerts (uEdgesG T₀) :=
    Or.inr ⟨e₀, he₀, Or.inl rfl⟩
  have hb : e₀.2.1 ∈ Set.range Sum.inl ∪ edgeVerts (uEdgesG T₀) :=
    Or.inr ⟨e₀, he₀, Or.inr rfl⟩
  have hlabT : ∀ i : Fin n, i ∈ T₀.labels ↔ i ∈ T.labels := fun i => by
    rw [← mem_labelSet, ← mem_labelSet, hL]
  obtain ⟨s', hs', href⟩ : ∃ s' ∈ utreeEdges T, ∀ i j : Fin n, i ∈ T₀.labels → j ∈ T₀.labels →
      (i ∈ s.1 ↔ j ∈ s.1) → (i ∈ s'.1 ↔ j ∈ s'.1) := by
    have transfer : ∀ i j : Fin n, i ∈ T₀.labels → j ∈ T₀.labels → (i ∈ s.1 ↔ j ∈ s.1) →
        Reach (uEdgesG T) (φ e₀.1) (φ e₀.2.1) (.inl i) (.inl j) := by
      intro i j hi hj hij
      have h1 := (hR₀ i j hi hj).mpr hij
      have h2 := reach_map hD hinj hmap ha hb h1
      rwa [hleaf, hleaf] at h2
    rcases hmap e₀ he₀ with he' | he'
    · obtain ⟨s', hs', -, hR'⟩ := forall₂_exists_right (forall₂_uEdgesG hnd) he'
      exact ⟨s', hs', fun i j hi hj hij => (hR' i j ((hlabT i).mp hi) ((hlabT j).mp hj)).mp
        (transfer i j hi hj hij)⟩
    · obtain ⟨s', hs', -, hR'⟩ := forall₂_exists_right (forall₂_uEdgesG hnd) he'
      exact ⟨s', hs', fun i j hi hj hij => (hR' i j ((hlabT i).mp hi) ((hlabT j).mp hj)).mp
        (reach_swap.mp (transfer i j hi hj hij))⟩
  -- the two sides agree up to complement
  have hs₀ : s.1 ∈ sideSet T₀ := mem_sideSet.mpr ⟨s, hs, Or.inl rfl⟩
  have hs₀' : L \ s.1 ∈ sideSet T₀ := mem_sideSet.mpr ⟨s, hs, Or.inr rfl⟩
  have hsT : s'.1 ∈ sideSet T := mem_sideSet.mpr ⟨s', hs', Or.inl rfl⟩
  obtain ⟨hne, -⟩ := nonempty_ne_of_mem_sideSet hnd₀ hs₀
  obtain ⟨hne', -⟩ := nonempty_ne_of_mem_sideSet hnd₀ hs₀'
  obtain ⟨hneT, hneqT⟩ := nonempty_ne_of_mem_sideSet hnd hsT
  have hsub₀ : s.1 ⊆ L := subset_labelSet_of_mem_sideSet hs₀
  have hsubT : s'.1 ⊆ L := hL ▸ subset_labelSet_of_mem_sideSet hsT
  have hcases := eq_or_eq_sdiff_of_refines hsub₀ hsubT hne hne' hneT (hL ▸ hneqT)
    (fun i hi j hj => href i j (mem_labelSet.mp hi) (mem_labelSet.mp hj))
  have hcompT : L \ s'.1 ∈ sideSet T := by rw [← hL]; exact sdiff_mem_sideSet hsT
  rcases hSs with rfl | rfl <;> rcases hcases with hc | hc
  · exact hc ▸ hsT
  · rw [hc, Finset.sdiff_sdiff_eq_self hsub₀] at hcompT; exact hcompT
  · rw [hc] at hcompT; exact hcompT
  · rw [← hc]; exact hsT

/-- **Positivity of the blow-up distance** (`BlowupPos`): regular phylogenies on `n ≥ 2` taxa with
different split sets are at blow-up distance at least `1`. For the source's definition this follows
from its observation, after Definition 5.1, that its blow-up distance satisfies the axioms of a
metric; it is proved here for this formalization's definition.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (the remark after Definition 5.1)][roch2017phase]. -/
theorem blowupPos (f g Δ : ℝ) : BlowupPos f g Δ := by
  intro n hn T₀ h₀ T h hne
  by_contra hlt
  push Not at hlt
  have h0 : blowupDist T₀ T = 0 := by omega
  have hB := blowupLE_blowupDist T₀ T
  rw [h0] at hB
  have hL : labelSet T = labelSet T₀ := by rw [labelSet_eq_univ h.1, labelSet_eq_univ h₀.1]
  have hsub := sideSet_subset_of_blowupLE_zero h₀.1.1 h.1.1 hL hB
  have hcard : (sideSet T).card ≤ (sideSet T₀).card := by
    rw [card_sideSet h.1.1, card_sideSet h₀.1.1, labels_length_eq h.1, labels_length_eq h₀.1]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  apply hne
  rw [utreeSplitSet_eq_sideSet h.1, utreeSplitSet_eq_sideSet h₀.1, heq]

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
