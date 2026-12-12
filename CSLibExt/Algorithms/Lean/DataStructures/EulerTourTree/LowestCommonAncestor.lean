/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree.Depth
public import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin

/-!
# Lowest common ancestors by Euler-tour range minima

For distinct vertex labels, the minimum depth between two tour positions identifies the deepest
vertex on both root paths. Visits in the same child excursion reduce to that subtree. Between
different child excursions the tour returns to the parent, their deepest common ancestor. This
works for arbitrary visits; first occurrences give the usual reduction to range minimum queries.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EulerTourTree.Tree

/-- A lowest common ancestor lies on both root paths and is at least as deep
as every common vertex. On a valid tree, a vertex's index in either root path
is its depth in edges; the paths include their targets. -/
def IsLowestCommonAncestor {V : Type*} [DecidableEq V]
    (t : Tree V) (u v w : V) : Prop :=
  ∃ pu pv : List V,
    LinkCutTree.rootPath u t = some pu ∧
    LinkCutTree.rootPath v t = some pv ∧
    w ∈ pu ∧ w ∈ pv ∧
    ∀ x : V, x ∈ pu → x ∈ pv → pu.idxOf x ≤ pu.idxOf w

namespace RangeMinimum

variable {V : Type*}

-- Use optional indexing so reindexing an interval in a concatenation carries no casts.
private def Sound (R : V → V → V → Prop) (L : List (V × ℕ)) : Prop :=
  ∀ {i j k : ℕ} {a b z : V × ℕ}, i ≤ k → k ≤ j →
    L[i]? = some a → L[j]? = some b → L[k]? = some z →
    (∀ h e, i ≤ h → h ≤ j → L[h]? = some e → z.2 ≤ e.2) → R a.1 b.1 z.1

private theorem sound_single (R : V → V → V → Prop) (x : V × ℕ) (h : R x.1 x.1 x.1) :
    Sound R [x] := by
  intro i j k a b z _ _ ha hb hz _
  have h1 := List.mem_of_getElem? ha
  have h2 := List.mem_of_getElem? hb
  have h3 := List.mem_of_getElem? hz
  simp only [List.mem_singleton] at h1 h2 h3
  simpa only [h1, h2, h3] using h

private theorem sound_mono {P Q : V → V → V → Prop} {L : List (V × ℕ)} (ok : Sound P L)
    (f : ∀ u v w, P u v w → Q u v w) : Sound Q L := by
  intro i j k a b z hik hkj hi hj hk hm
  exact f _ _ _ (ok hik hkj hi hj hk hm)

-- Intervals internal to a block inherit its minimum rule. A cross-block interval contains
-- the joining root, either as a singleton first block or as the first entry of the second.
private theorem sound_append {R : V → V → V → Prop} {A B : List (V × ℕ)} {r : V} {d : ℕ}
    (left : Sound R A) (right : Sound R B)
    (pivot : A = [(r, d)] ∨ B[0]? = some (r, d))
    (shallow : ∀ z ∈ A ++ B, z.2 ≤ d → z.1 = r)
    (cross : ∀ a ∈ A, ∀ b ∈ B, R a.1 b.1 r) : Sound R (A ++ B) := by
  intro i j k a b z hik hkj hi hj hk hm
  by_cases hjA : j < A.length
  · rw [List.getElem?_append_left (show i < A.length by omega)] at hi
    rw [List.getElem?_append_left hjA] at hj
    rw [List.getElem?_append_left (show k < A.length by omega)] at hk
    apply left hik hkj hi hj hk
    intro h e hih hhj he
    exact hm _ _ hih hhj ((List.getElem?_append_left (by omega)).trans he)
  have hjB : A.length ≤ j := by omega
  by_cases hiA : i < A.length
  · have ha := List.mem_of_getElem? ((List.getElem?_append_left hiA).symm.trans hi)
    have hb := List.mem_of_getElem? ((List.getElem?_append_right hjB).symm.trans hj)
    have hz : z.2 ≤ d := by
      rcases pivot with rfl | first
      · have e : i = 0 := by simpa using hiA
        subst i; exact hm 0 (r, d) (by omega) (by omega) rfl
      · exact hm A.length (r, d) hiA.le hjB (by simpa [List.getElem?_append_right] using first)
    rw [shallow z (List.mem_of_getElem? hk) hz]
    exact cross a ha b hb
  · have hiB : A.length ≤ i := by omega
    have hkB : A.length ≤ k := by omega
    rw [List.getElem?_append_right hiB] at hi
    rw [List.getElem?_append_right hjB] at hj
    rw [List.getElem?_append_right hkB] at hk
    apply right (Nat.sub_le_sub_right hik _) (Nat.sub_le_sub_right hkj _) hi hj hk
    intro h e hih hhj he
    exact hm (A.length + h) e (by omega) (by omega) (by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact he)

private theorem vertex_of_visit {t : Tree V} {d : ℕ} {x : V × ℕ}
    (hx : x ∈ depthTour d t) : x.1 ∈ vertices t := by
  apply (mem_tour_iff t _).mp
  rw [← map_fst_depthTour d t]; exact List.mem_map_of_mem hx

private theorem shallow_visit (t : Tree V) (d : ℕ) :
    ∀ e ∈ depthTour d t, d ≤ e.2 ∧ (e.2 ≤ d → e.1 = t.root) := by
  induction t using children_ind generalizing d with
  | node r cs ih =>
    intro e he
    rw [depthTour_node, List.mem_cons, List.mem_flatMap] at he
    rcases he with rfl | ⟨c, hc, h⟩
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    rcases List.mem_append.mp h with sub | ret
    · have deeper := (ih c hc (d + 1) e sub).1
      exact ⟨by omega, fun _ ↦ by omega⟩
    · obtain rfl := List.mem_singleton.mp ret; exact ⟨le_rfl, fun _ ↦ rfl⟩

private theorem first_root (t : Tree V) (d : ℕ) : (depthTour d t)[0]? = some (t.root, d) := by
  cases t with | node r cs => simp [depthTour_node, root]

variable [DecidableEq V]
open LinkCutTree (rootPath)

private abbrev Both (t : Tree V) (u v w : V) :=
  IsLowestCommonAncestor t u v w ∧ IsLowestCommonAncestor t v u w

private theorem root_pair {r y : V} {cs : List (Tree V)} (hy : y ∈ vertices (.node r cs)) :
    Both (.node r cs) r y r := by
  obtain ⟨p, hp⟩ := LinkCutTree.rootPath_eq_some_of_mem hy
  have hr : rootPath r (.node r cs) = some [r] := by simp [rootPath]
  have hrp : r ∈ p := List.mem_of_head? (LinkCutTree.head?_rootPath hp)
  constructor
  · refine ⟨[r], p, hr, hp, by simp, hrp, ?_⟩
    intro z hz _; obtain rfl := List.mem_singleton.mp hz; rfl
  · refine ⟨p, [r], hp, hr, hrp, by simp, ?_⟩
    intro z _ hz; obtain rfl := List.mem_singleton.mp hz; rfl

private theorem path_mem {t : Tree V} {x : V} {p : List V} (hp : rootPath x t = some p) :
    x ∈ vertices t :=
  LinkCutTree.mem_rootPath hp (List.mem_of_getLast? (LinkCutTree.getLast?_rootPath hp))

section Branch
variable {r : V} {c : Tree V} {cs : List (Tree V)}
private abbrev Rest (r : V) (cs : List (Tree V)) : Tree V := .node r cs
private abbrev Whole (r : V) (c : Tree V) (cs : List (Tree V)) : Tree V := .node r (c :: cs)

omit [DecidableEq V] in
private theorem split_valid (h : Valid (Whole r c cs)) :
    Valid c ∧ Valid (Rest r cs) ∧ List.Disjoint (vertices c) (vertices (Rest r cs)) := by
  simp only [Whole, Rest, valid_iff, vertices_node, List.flatMap_cons, List.nodup_cons,
    List.nodup_append, List.mem_append, not_or] at h ⊢
  refine ⟨h.2.1, ⟨h.1.2, h.2.2.1⟩, ?_⟩
  intro x hxc hxr
  rcases List.mem_cons.mp hxr with rfl | hxr
  · exact h.1.1 hxc
  · exact h.2.2.2 x hxc x hxr rfl

private theorem child_path {x : V} {p : List V} (hp : rootPath x c = some p)
    (sep : List.Disjoint (vertices c) (vertices (Rest r cs))) :
    rootPath x (Whole r c cs) = some (r :: p) := by
  have ne : r ≠ x := by
    rintro rfl; exact sep (path_mem hp) (by simp [Rest, vertices_node])
  simp [rootPath, ne, rootPath.rootPathList, hp]

private theorem rest_path {x : V} (hx : x ∈ vertices (Rest r cs))
    (sep : List.Disjoint (vertices c) (vertices (Rest r cs))) :
    rootPath x (Whole r c cs) = rootPath x (Rest r cs) := by
  have miss : rootPath x c = none := by
    cases h : rootPath x c with
    | none => rfl
    | some p => exact False.elim (sep (path_mem h) hx)
  simp [rootPath, rootPath.rootPathList, miss]

private theorem lift_child {u v w : V} (h : IsLowestCommonAncestor c u v w)
    (sep : List.Disjoint (vertices c) (vertices (Rest r cs))) :
    IsLowestCommonAncestor (Whole r c cs) u v w := by
  obtain ⟨p, q, hp, hq, hw, hw', max⟩ := h
  have ne : r ≠ w := by
    rintro rfl; exact sep (LinkCutTree.mem_rootPath hp hw) (by simp [Rest, vertices_node])
  refine ⟨r :: p, r :: q, child_path hp sep, child_path hq sep, by simp [hw], by simp [hw'], ?_⟩
  intro x hx hy
  by_cases hx' : r = x
  · subst x; simp
  · rw [List.idxOf_cons_ne p hx', List.idxOf_cons_ne p ne]
    exact Nat.succ_le_succ (max x ((List.mem_cons.mp hx).resolve_left (Ne.symm hx'))
      ((List.mem_cons.mp hy).resolve_left (Ne.symm hx')))

private theorem lift_rest {u v w : V} (h : IsLowestCommonAncestor (Rest r cs) u v w)
    (sep : List.Disjoint (vertices c) (vertices (Rest r cs))) :
    IsLowestCommonAncestor (Whole r c cs) u v w := by
  obtain ⟨p, q, hp, hq, hw, hw', max⟩ := h
  exact ⟨p, q, (rest_path (path_mem hp) sep).trans hp, (rest_path (path_mem hq) sep).trans hq,
    hw, hw', max⟩

private theorem across_root {u v : V} (hu : u ∈ vertices c) (hv : v ∈ vertices (Rest r cs))
    (sep : List.Disjoint (vertices c) (vertices (Rest r cs))) : Both (Whole r c cs) u v r := by
  obtain ⟨p, hp⟩ := LinkCutTree.rootPath_eq_some_of_mem hu
  obtain ⟨q, hq⟩ := LinkCutTree.rootPath_eq_some_of_mem hv
  have hy := (rest_path hv sep).trans hq
  have hr : r ∈ q := List.mem_of_head? (LinkCutTree.head?_rootPath hq)
  have only (z : V) (hz : z ∈ r :: p) (hz' : z ∈ q) : z = r := by
    rcases List.mem_cons.mp hz with eq | inside
    · exact eq
    · exact False.elim (sep (LinkCutTree.mem_rootPath hp inside) (LinkCutTree.mem_rootPath hq hz'))
  constructor
  · refine ⟨r :: p, q, child_path hp sep, hy, by simp, hr, ?_⟩
    intro z hz hz'; rw [only z hz hz']
  · refine ⟨q, r :: p, hy, child_path hp sep, hr, by simp, ?_⟩
    intro z hz hz'; rw [only z hz' hz]

end Branch

-- Split the children after the first child. The tour is a root visit, the whole first-child
-- excursion, and then the tour of the root with the remaining children, starting at the root.
private theorem tour_sound (t : Tree V) : ∀ d, Valid t → Sound (Both t) (depthTour d t) := by
  induction t using children_ind with
  | node r cs ih =>
    induction cs with
    | nil =>
      intro d _
      rw [depthTour_node]; simp only [List.flatMap_nil]
      exact sound_single _ _ (root_pair (by simp [vertices_node]))
    | cons c cs tail =>
      intro d valid
      obtain ⟨vc, vr, sep⟩ := split_valid valid
      let B := depthTour (d + 1) c
      let C := depthTour d (Rest r cs)
      let A := [(r, d)] ++ B
      let R := Both (Whole r c cs)
      have eq : depthTour d (Whole r c cs) = A ++ C := by
        simp [Whole, A, B, C, depthTour_node, List.append_assoc]
      have top (z : V × ℕ) (hz : z ∈ A ++ C) (hd : z.2 ≤ d) : z.1 = r :=
        (shallow_visit (Whole r c cs) d z (eq ▸ hz)).2 hd
      have within : Sound R A := by
        refine sound_append (R := R) (r := r) (d := d) (A := [(r, d)]) (B := B) ?_ ?_ ?_ ?_ ?_
        · exact sound_single _ _ (root_pair (by simp [vertices_node]))
        · refine sound_mono (Q := R) (ih c (by simp) (d + 1) vc) ?_
          intro a b z h
          exact ⟨lift_child h.1 sep, lift_child h.2 sep⟩
        · exact Or.inl rfl
        · exact fun z hz ↦ top z (List.mem_append_left _ hz)
        · intro a ha b hb; obtain rfl := List.mem_singleton.mp ha
          have h := vertex_of_visit (t := c) hb
          exact root_pair (by simp [vertices_node, h])
      rw [eq]
      apply sound_append (r := r) (d := d) within
      · refine sound_mono (Q := R) (tail (fun c' hc' ↦ ih c' (List.mem_cons_of_mem _ hc')) d vr) ?_
        intro a b z h; exact ⟨lift_rest h.1 sep, lift_rest h.2 sep⟩
      · exact Or.inr (first_root _ _)
      · exact top
      · intro a ha b hb
        have hy := vertex_of_visit (t := Rest r cs) hb
        rcases List.mem_append.mp ha with hr | hc
        · obtain rfl := List.mem_singleton.mp hr
          have hy' : b.1 ∈ vertices (Whole r c cs) := by
            simp only [Whole, Rest, vertices_node, List.flatMap_cons, List.mem_cons,
              List.mem_append] at hy ⊢
            tauto
          exact root_pair hy'
        · exact across_root (vertex_of_visit (t := c) hc) hy sep

end RangeMinimum

/-- **Any shallowest Euler visit between two visits gives the lowest common ancestor.**
In a rooted ordered tree with distinct labels, let $i\le k\le j$ index visits in its Euler
tour. If the depth at $k$ is minimal on the inclusive interval, the vertex at $k$ is a lowest
common ancestor of the endpoint labels in either order. The endpoints may be arbitrary visits,
not necessarily first visits; adding a common initial depth does not change the conclusion.

Source: Bender and Farach-Colton, [*The LCA Problem Revisited*, §2, Observation 4 and footnote 2, p. 3](https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf#page=3),
for the arbitrary-occurrence reduction. The offset form follows by the same tree decomposition. -/
theorem isLowestCommonAncestor_of_depthTour_minimum {V : Type*} [DecidableEq V] (t : Tree V)
    (ht : Valid t) (d : ℕ) (i j k : Fin (depthTour d t).length) (hik : i ≤ k) (hkj : k ≤ j)
    (minimum : ∀ h : Fin (depthTour d t).length, i ≤ h → h ≤ j →
      ((depthTour d t).get k).2 ≤ ((depthTour d t).get h).2) :
    let E := depthTour d t
    IsLowestCommonAncestor t (E.get i).1 (E.get j).1 (E.get k).1 ∧
      IsLowestCommonAncestor t (E.get j).1 (E.get i).1 (E.get k).1 := by
  apply RangeMinimum.tour_sound t d ht (i := i.val) (j := j.val) (k := k.val) hik hkj
    (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem j.isLt)
    (List.getElem?_eq_getElem k.isLt)
  intro h e hih hhj he
  obtain ⟨hh, rfl⟩ := List.getElem?_eq_some_iff.mp he
  exact minimum ⟨h, hh⟩ hih hhj

/-- **Uniqueness of a deepest common vertex on two root paths.**
If two labels both satisfy the root-path definition of lowest common ancestor for the same
ordered endpoints, they agree: their first indices on the first path must coincide. The
root-path lookup is deterministic, so label validity is not needed for this implication.

Source: Bender and Farach-Colton, [*The LCA Problem Revisited*, §2, Problem 1, p. 2](https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf#page=2),
for the tree notion. The index-based uniqueness argument is proved here. -/
theorem IsLowestCommonAncestor.unique {V : Type*} [DecidableEq V] {t : Tree V} {u v w w' : V}
    (h : IsLowestCommonAncestor t u v w) (h' : IsLowestCommonAncestor t u v w') : w = w' := by
  obtain ⟨p, q, hp, hq, hw, hwq, lm⟩ := h
  obtain ⟨p', q', hp', hq', hw', hwq', lm'⟩ := h'
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  exact (List.idxOf_inj hw).mp (le_antisymm (lm' _ hw hwq) (lm _ hw' hwq'))

/-- **Lowest common ancestors from Euler-tour depth minima.** In a finite,
nonempty rooted ordered tree with distinct vertex labels, the inclusive interval
between the first Euler-tour occurrences of two vertices has a minimum-depth
visit, and every such visit returns their lowest common ancestor. Ties can
change the index but not the vertex. This includes equal query vertices, whose
interval is a singleton, and counts each vertex as its own ancestor.

`Tree` is intrinsically finite and nonempty; `hvalid` requires distinct labels.
`depthTour 0 t` records the root and every edge-traversal destination, including
returns to parents, with depths measured in edges from the root. Its length is
`2 * size t - 1` by `depthTour_length_add_one`; forgetting depths gives `tour t`
by `map_fst_depthTour`. `idxOf` selects first occurrences, and the bounds below
ensure they exist. `Fin` indices exclude visits outside the tour.

Source: M. A. Bender and M. Farach-Colton, *The LCA Problem Revisited*, LATIN
2000, §2, Lemma 3, Observation 4 and footnote 1.
https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf -/
theorem lowest_common_ancestor_of_depth_minimum
    {V : Type*} [DecidableEq V] (t : Tree V) (hvalid : Valid t)
    (u v : V) (hu : u ∈ vertices t) (hv : v ∈ vertices t) :
    let E := depthTour 0 t
    let fu := (tour t).idxOf u
    let fv := (tour t).idxOf v
    let a := min fu fv
    let b := max fu fv
    let IsMinimum := fun i : Fin E.length =>
      a ≤ i.val ∧ i.val ≤ b ∧
        ∀ j : Fin E.length, a ≤ j.val → j.val ≤ b →
          (E.get i).2 ≤ (E.get j).2
    fu < E.length ∧ fv < E.length ∧
      ∃ w : V, IsLowestCommonAncestor t u v w ∧
        (∃ i : Fin E.length, IsMinimum i) ∧
        ∀ i : Fin E.length, IsMinimum i → (E.get i).1 = w := by
  classical
  let E := depthTour 0 t
  have lens : E.length = (tour t).length := by
    rw [← map_fst_depthTour 0 t, List.length_map]
  have idx (x : V) (hx : x ∈ vertices t) : (tour t).idxOf x < E.length := by
    rw [lens, List.idxOf_lt_length_iff]; exact (mem_tour_iff t x).mpr hx
  let i : Fin E.length := ⟨_, idx u hu⟩
  let j : Fin E.length := ⟨_, idx v hv⟩
  have rep (x : V) (hx : x ∈ vertices t) : (E.get ⟨_, idx x hx⟩).1 = x := by
    have h := congrArg (fun l : List V ↦ l[(tour t).idxOf x]?) (map_fst_depthTour 0 t)
    change ((depthTour 0 t).map Prod.fst)[(tour t).idxOf x]? = _ at h
    rw [List.getElem?_map, List.getElem?_idxOf ((mem_tour_iff t x).mpr hx),
      List.getElem?_eq_getElem (idx x hx)] at h
    exact Option.some.inj h
  let J := Finset.Icc (min i j) (max i j)
  have ne : J.Nonempty := ⟨i, Finset.mem_Icc.mpr ⟨min_le_left .., le_max_left ..⟩⟩
  obtain ⟨k, hk, minimal⟩ := J.exists_min_image (fun h ↦ (E.get h).2) ne
  let M (a : Fin E.length) := min i.val j.val ≤ a.val ∧ a.val ≤ max i.val j.val ∧
    ∀ b : Fin E.length, min i.val j.val ≤ b.val → b.val ≤ max i.val j.val →
      (E.get a).2 ≤ (E.get b).2
  have cert (a : Fin E.length) (ha : M a) : IsLowestCommonAncestor t u v (E.get a).1 := by
    obtain ⟨lo, hi, m⟩ := ha
    rw [← rep u hu, ← rep v hv]
    rcases le_total i.val j.val with le | le
    · simp only [min_eq_left le, max_eq_right le] at lo hi m
      exact (isLowestCommonAncestor_of_depthTour_minimum t hvalid 0 i j a lo hi m).1
    · simp only [min_eq_right le, max_eq_left le] at lo hi m
      exact (isLowestCommonAncestor_of_depthTour_minimum t hvalid 0 j i a lo hi m).2
  have mk : M k := ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2,
    fun h lo hi ↦ minimal h (Finset.mem_Icc.mpr ⟨lo, hi⟩)⟩
  refine ⟨idx u hu, idx v hv, (E.get k).1, cert k mk, ⟨k, mk⟩, ?_⟩
  exact fun a ha ↦ (cert a ha).unique (cert k mk)

end Cslib.Algorithms.Lean.EulerTourTree.Tree
