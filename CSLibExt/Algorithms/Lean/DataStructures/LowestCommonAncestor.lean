/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree.Depth
public import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree

/-!
# Lowest common ancestors from Euler-tour depth minima

`Tree.IsLowestCommonAncestor t u v w` says that `w` lies on the root paths
`LinkCutTree.rootPath u t` and `LinkCutTree.rootPath v t` and is at least as deep
as every vertex on both. `Tree.lowest_common_ancestor_of_depth_minimum` reduces
lowest common ancestors to range-minimum queries over the depth-annotated Euler
tour `Tree.depthTour 0 t`: on a tree with distinct labels, every minimum-depth
visit between the first occurrences of two vertices is their lowest common
ancestor.

The proof follows the structure of the tour. If one query vertex is the root,
the interval starts at the root's first visit. If the two vertices lie in the
same child subtree, the interval lies inside that subtree's contiguous block.
Otherwise they lie in different child subtrees, and the tour returns to the root
between the two blocks. Every visit of a tree with root depth `d` has depth at
least `d`, with equality only at the root.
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

section Helpers

variable {V : Type*}

/-- Every visit of `depthTour d t` has depth at least `d`. -/
private theorem le_snd_of_mem_depthTour (t : Tree V) :
    ∀ (d : ℕ) (e : V × ℕ), e ∈ depthTour d t → d ≤ e.2 := by
  induction t using Tree.children_ind with
  | node r cs ih =>
      intro d e he
      rw [depthTour_node] at he
      simp only [List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil,
    or_false] at he
      rcases he with rfl | ⟨c, hc, he | rfl⟩
      · exact le_rfl
      · exact Nat.le_of_succ_le (ih c hc (d + 1) e he)
      · exact le_rfl

/-- A visit of `depthTour d t` at depth `d` is a visit of the root. -/
private theorem fst_eq_of_mem_depthTour_node {d : ℕ} {r : V} {cs : List (Tree V)}
    {e : V × ℕ} (he : e ∈ depthTour d (.node r cs)) (hd : e.2 = d) : e.1 = r := by
  rw [depthTour_node] at he
  simp only [List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | ⟨c, hc, he | rfl⟩
  · rfl
  · have := le_snd_of_mem_depthTour c (d + 1) e he
    omega
  · rfl

/-- In the visits of `E` with index in `[a, b]`, the pair `(w, k)` occurs, every
depth is at least `k`, and every visit at depth `k` is a visit of `w`. -/
private def MinWindow (E : List (V × ℕ)) (a b : ℕ) (w : V) (k : ℕ) : Prop :=
  (∃ i, ∃ h : i < E.length, a ≤ i ∧ i ≤ b ∧ E[i] = (w, k)) ∧
    ∀ j, ∀ h : j < E.length, a ≤ j → j ≤ b → k ≤ E[j].2 ∧ (E[j].2 = k → E[j].1 = w)

/-- An interval containing a visit of the root, at the root's depth, has the root
as its only minimum-depth vertex. -/
private theorem minWindow_root {d : ℕ} {r : V} {cs : List (Tree V)} {a b i : ℕ}
    (hi : (depthTour d (.node r cs))[i]? = some (r, d)) (ha : a ≤ i) (hb : i ≤ b) :
    MinWindow (depthTour d (.node r cs)) a b r d := by
  obtain ⟨h, hi⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨⟨i, h, ha, hb, hi⟩, fun j hj _ _ => ⟨?_, fun hd => ?_⟩⟩
  · exact le_snd_of_mem_depthTour _ d _ (List.getElem_mem hj)
  · exact fst_eq_of_mem_depthTour_node (List.getElem_mem hj) hd

/-- `MinWindow` transfers from a block to the same block inside a longer list. -/
private theorem minWindow_append {P M Q : List (V × ℕ)} {a b : ℕ} {w : V} {k : ℕ}
    (hM : MinWindow M a b w k) (hb : b < M.length) :
    MinWindow (P ++ M ++ Q) (P.length + a) (P.length + b) w k := by
  obtain ⟨⟨i, hi, hai, hib, hiw⟩, hall⟩ := hM
  have key : ∀ j (hj : j < M.length),
      (P ++ M ++ Q)[P.length + j]'(by simp; omega) = M[j] := by
    intro j hj
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  refine ⟨⟨P.length + i, by simp; omega, by omega, by omega, by rw [key i hi, hiw]⟩, ?_⟩
  intro j hj haj hjb
  obtain ⟨m, rfl⟩ : ∃ m, j = P.length + m := ⟨j - P.length, by omega⟩
  have hm : m < M.length := by omega
  rw [key m hm]
  exact hall m hm (by omega) (by omega)

/-- The visits of the tour of `.node r cs` before its child `c`, where
`cs = cs₁ ++ c :: cs₂`. -/
private def tourPrefix (d : ℕ) (r : V) (cs₁ : List (Tree V)) : List (V × ℕ) :=
  (r, d) :: cs₁.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])

private theorem depthTour_node_split (d : ℕ) (r : V) (cs₁ cs₂ : List (Tree V))
    (c : Tree V) :
    depthTour d (.node r (cs₁ ++ c :: cs₂)) =
      tourPrefix d r cs₁ ++ depthTour (d + 1) c ++
        ((r, d) :: cs₂.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])) := by
  rw [depthTour_node]
  simp [tourPrefix, List.flatMap_append]

private theorem mem_map_fst_flatMap {d : ℕ} {r x : V} {cs : List (Tree V)}
    (hx : x ∈ (cs.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])).map Prod.fst) :
    x = r ∨ x ∈ cs.flatMap vertices := by
  simp only [List.map_flatMap, List.map_append, map_fst_depthTour, List.mem_flatMap,
    List.mem_append, mem_tour_iff, List.map_cons, List.map_nil, List.mem_singleton] at hx
  rcases hx with ⟨c, hc, hx | hx⟩
  · exact Or.inr (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
  · exact Or.inl hx

private theorem mem_map_fst_tourPrefix {d : ℕ} {r x : V} {cs : List (Tree V)}
    (hx : x ∈ (tourPrefix d r cs).map Prod.fst) : x = r ∨ x ∈ cs.flatMap vertices := by
  rw [tourPrefix, List.map_cons, List.mem_cons] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact mem_map_fst_flatMap hx

/-- Distinct labels of `.node r (cs₁ ++ c :: cs₂)`, split along the child `c`. -/
private theorem valid_node_split {r : V} {cs₁ cs₂ : List (Tree V)} {c : Tree V}
    (h : Valid (.node r (cs₁ ++ c :: cs₂))) :
    r ∉ cs₁.flatMap vertices ∧ r ∉ vertices c ∧ r ∉ cs₂.flatMap vertices ∧
      Valid c ∧ (∀ x ∈ cs₁.flatMap vertices, x ∉ vertices c) ∧
      (∀ x ∈ vertices c, x ∉ cs₂.flatMap vertices) ∧
      (∀ x ∈ cs₁.flatMap vertices, x ∉ cs₂.flatMap vertices) := by
  rw [Valid, vertices_node, List.flatMap_append, List.flatMap_cons, List.nodup_cons,
    List.nodup_append, List.nodup_append] at h
  obtain ⟨hr, -, ⟨hc, -, hcC⟩, hAB⟩ := h
  simp only [List.mem_append, not_or] at hr
  refine ⟨hr.1, hr.2.1, hr.2.2, hc, ?_, ?_, ?_⟩
  · intro x hx hxc
    exact hAB x hx x (List.mem_append_left _ hxc) rfl
  · intro x hx hxC
    exact hcC x hx x hxC rfl
  · intro x hx hxC
    exact hAB x hx x (List.mem_append_right _ hxC) rfl

variable [DecidableEq V]

/-- The first visit of a vertex of the child `c` lies inside the block of `c`. -/
private theorem idxOf_tour_child {r x : V} {cs₁ cs₂ : List (Tree V)} {c : Tree V}
    (d : ℕ) (h : Valid (.node r (cs₁ ++ c :: cs₂))) (hx : x ∈ vertices c) :
    (tour (.node r (cs₁ ++ c :: cs₂))).idxOf x =
      (tourPrefix d r cs₁).length + (tour c).idxOf x := by
  obtain ⟨-, hrc, -, -, h1c, -, -⟩ := valid_node_split h
  have hxP : x ∉ (tourPrefix d r cs₁).map Prod.fst := by
    intro hm
    rcases mem_map_fst_tourPrefix hm with hxr | hm
    · exact hrc (hxr ▸ hx)
    · exact h1c x hm hx
  have hxc : x ∈ tour c := (mem_tour_iff c x).mpr hx
  rw [← map_fst_depthTour d, depthTour_node_split, List.append_assoc, List.map_append,
    List.idxOf_append, List.map_append, List.idxOf_append]
  simp only [hxP, hxc, ↓reduceIte, List.length_map, map_fst_depthTour]
  omega

/-- Between the first visits of a vertex of the child `c` and of a vertex of a
later child, the tour returns to the root. -/
private theorem exists_root_between {r x y : V} {cs₁ cs₂ : List (Tree V)} {c : Tree V}
    (d : ℕ) (h : Valid (.node r (cs₁ ++ c :: cs₂))) (hx : x ∈ vertices c)
    (hy : y ∈ cs₂.flatMap vertices) :
    ∃ i, (depthTour d (.node r (cs₁ ++ c :: cs₂)))[i]? = some (r, d) ∧
      (tour (.node r (cs₁ ++ c :: cs₂))).idxOf x < i ∧
      i < (tour (.node r (cs₁ ++ c :: cs₂))).idxOf y := by
  obtain ⟨-, -, hr2, -, -, hc2, h13⟩ := valid_node_split h
  refine ⟨(tourPrefix d r cs₁).length + (depthTour (d + 1) c).length, ?_, ?_, ?_⟩
  · rw [depthTour_node_split, List.getElem?_append_right (by simp)]
    simp
  · rw [idxOf_tour_child d h hx]
    have hlt : (tour c).idxOf x < (tour c).length :=
      List.idxOf_lt_length_of_mem ((mem_tour_iff c x).mpr hx)
    have hlen : (depthTour (d + 1) c).length = (tour c).length := by
      rw [← map_fst_depthTour (d + 1) c, List.length_map]
    omega
  · have hyP : y ∉ (tourPrefix d r cs₁ ++ depthTour (d + 1) c ++ [(r, d)]).map Prod.fst := by
      simp only [List.map_append, List.mem_append, map_fst_depthTour, mem_tour_iff,
        List.map_cons, List.map_nil, List.mem_singleton, not_or]
      refine ⟨⟨fun hm => ?_, fun hm => hc2 y hm hy⟩, fun hyr => hr2 (hyr ▸ hy)⟩
      rcases mem_map_fst_tourPrefix hm with hyr | hm
      · exact hr2 (hyr ▸ hy)
      · exact h13 y hm hy
    have hsplit : (depthTour d (.node r (cs₁ ++ c :: cs₂))).map Prod.fst =
        (tourPrefix d r cs₁ ++ depthTour (d + 1) c ++ [(r, d)]).map Prod.fst ++
          (cs₂.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])).map Prod.fst := by
      rw [depthTour_node_split]
      simp
    rw [← map_fst_depthTour d, hsplit, List.idxOf_append]
    simp only [hyP, ↓reduceIte, List.length_map, List.length_append, List.length_singleton]
    omega

private theorem mem_of_rootPath {x : V} {t : Tree V} {p : List V}
    (h : LinkCutTree.rootPath x t = some p) : x ∈ p :=
  List.mem_of_getLast? (LinkCutTree.getLast?_rootPath h)

private theorem root_mem_rootPath {x : V} {t : Tree V} {p : List V}
    (h : LinkCutTree.rootPath x t = some p) : t.root ∈ p := by
  obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp (LinkCutTree.head?_rootPath h)
  exact List.mem_cons_self

private theorem rootPathList_eq {x : V} {cs : List (Tree V)} {c : Tree V} {p : List V}
    (hnd : (cs.flatMap vertices).Nodup) (hc : c ∈ cs)
    (hp : LinkCutTree.rootPath x c = some p) :
    LinkCutTree.rootPath.rootPathList x cs = some p := by
  induction cs with
  | nil => simp at hc
  | cons c₀ cs ih =>
      rw [List.flatMap_cons, List.nodup_append] at hnd
      rcases List.mem_cons.mp hc with rfl | hc
      · simp [LinkCutTree.rootPath.rootPathList, hp]
      · have hx : x ∈ cs.flatMap vertices :=
          List.mem_flatMap.mpr ⟨c, hc, LinkCutTree.mem_rootPath hp (mem_of_rootPath hp)⟩
        have h0 : LinkCutTree.rootPath x c₀ = none := by
          cases h0 : LinkCutTree.rootPath x c₀ with
          | none => rfl
          | some q =>
              exact absurd rfl
                (hnd.2.2 x (LinkCutTree.mem_rootPath h0 (mem_of_rootPath h0)) x hx)
        simp [LinkCutTree.rootPath.rootPathList, h0, ih hnd.2.1 hc]

/-- In a valid tree, the root path to a vertex of a child extends the root path in
that child by the root. -/
private theorem rootPath_node_of_mem {x r : V} {cs : List (Tree V)} {c : Tree V}
    {p : List V} (hv : Valid (.node r cs)) (hc : c ∈ cs)
    (hp : LinkCutTree.rootPath x c = some p) :
    LinkCutTree.rootPath x (.node r cs) = some (r :: p) := by
  rw [Valid, vertices_node, List.nodup_cons] at hv
  have hxr : r ≠ x := by
    rintro rfl
    exact hv.1 (List.mem_flatMap.mpr ⟨c, hc, LinkCutTree.mem_rootPath hp (mem_of_rootPath hp)⟩)
  simp [LinkCutTree.rootPath, hxr, rootPathList_eq hv.2 hc hp]

private theorem isLowestCommonAncestor_root_left {r v : V} {cs : List (Tree V)}
    (hv : v ∈ vertices (.node r cs)) : IsLowestCommonAncestor (.node r cs) r v r := by
  obtain ⟨pv, hpv⟩ := LinkCutTree.rootPath_eq_some_of_mem hv
  refine ⟨[r], pv, by simp [LinkCutTree.rootPath], hpv, List.mem_singleton_self _,
    root_mem_rootPath hpv, ?_⟩
  intro x hx _
  rw [List.mem_singleton] at hx
  subst hx
  exact le_rfl

private theorem isLowestCommonAncestor_root_right {r u : V} {cs : List (Tree V)}
    (hu : u ∈ vertices (.node r cs)) : IsLowestCommonAncestor (.node r cs) u r r := by
  obtain ⟨pu, hpu⟩ := LinkCutTree.rootPath_eq_some_of_mem hu
  refine ⟨pu, [r], hpu, by simp [LinkCutTree.rootPath], root_mem_rootPath hpu,
    List.mem_singleton_self _, ?_⟩
  intro x _ hx
  rw [List.mem_singleton] at hx
  subst hx
  exact le_rfl

/-- Vertices of children with disjoint vertex sets have the root as their lowest
common ancestor. -/
private theorem isLowestCommonAncestor_root_of_disjoint {r u v : V}
    {cs : List (Tree V)} {c c' : Tree V} (hv : Valid (.node r cs)) (hc : c ∈ cs)
    (hc' : c' ∈ cs) (huc : u ∈ vertices c) (hvc : v ∈ vertices c')
    (hdisj : ∀ x ∈ vertices c, x ∉ vertices c') :
    IsLowestCommonAncestor (.node r cs) u v r := by
  obtain ⟨pu, hpu⟩ := LinkCutTree.rootPath_eq_some_of_mem huc
  obtain ⟨pv, hpv⟩ := LinkCutTree.rootPath_eq_some_of_mem hvc
  refine ⟨r :: pu, r :: pv, rootPath_node_of_mem hv hc hpu, rootPath_node_of_mem hv hc' hpv,
    List.mem_cons_self, List.mem_cons_self, ?_⟩
  intro x hxu hxv
  rcases List.mem_cons.mp hxu with rfl | hxu
  · exact le_rfl
  · rcases List.mem_cons.mp hxv with rfl | hxv
    · exact le_rfl
    · exact absurd (LinkCutTree.mem_rootPath hpv hxv)
        (hdisj x (LinkCutTree.mem_rootPath hpu hxu))

/-- A lowest common ancestor in a child is one in a valid tree. -/
private theorem isLowestCommonAncestor_node_of_child {r u v w : V} {cs : List (Tree V)}
    {c : Tree V} (hv : Valid (.node r cs)) (hc : c ∈ cs)
    (h : IsLowestCommonAncestor c u v w) : IsLowestCommonAncestor (.node r cs) u v w := by
  obtain ⟨pu, pv, hpu, hpv, hwu, hwv, hmax⟩ := h
  have hrc : r ∉ vertices c := by
    have h' := hv
    rw [Valid, vertices_node, List.nodup_cons] at h'
    exact fun hr => h'.1 (List.mem_flatMap.mpr ⟨c, hc, hr⟩)
  have hne : ∀ y ∈ pu, r ≠ y := fun y hy hry =>
    hrc (hry ▸ LinkCutTree.mem_rootPath hpu hy)
  refine ⟨r :: pu, r :: pv, rootPath_node_of_mem hv hc hpu, rootPath_node_of_mem hv hc hpv,
    List.mem_cons_of_mem _ hwu, List.mem_cons_of_mem _ hwv, ?_⟩
  intro x hxu hxv
  rw [List.idxOf_cons_ne _ (hne w hwu)]
  rcases List.mem_cons.mp hxu with rfl | hxu
  · simp
  · rcases List.mem_cons.mp hxv with rfl | hxv
    · simp
    · rw [List.idxOf_cons_ne _ (hne x hxu)]
      exact Nat.succ_le_succ (hmax x hxu hxv)

/-- The main statement for a tour whose root has depth `d`, with the minimum
recorded as a `MinWindow`. -/
private theorem exists_minWindow (t : Tree V) :
    ∀ (d : ℕ) (u v : V), Valid t → u ∈ vertices t → v ∈ vertices t →
      ∃ w, IsLowestCommonAncestor t u v w ∧ ∃ k, MinWindow (depthTour d t)
        (min ((tour t).idxOf u) ((tour t).idxOf v))
        (max ((tour t).idxOf u) ((tour t).idxOf v)) w k := by
  induction t using Tree.children_ind with
  | node r cs ih =>
  intro d u v hvalid hu hv
  have hroot : (tour (.node r cs)).idxOf r = 0 := by
    rw [tour_node]
    exact List.idxOf_cons_self
  have hE0 : (depthTour d (.node r cs))[0]? = some (r, d) := by
    rw [depthTour_node]
    rfl
  by_cases hur : u = r
  · subst hur
    rw [hroot]
    exact ⟨u, isLowestCommonAncestor_root_left hv, d,
      minWindow_root hE0 (by omega) (by omega)⟩
  by_cases hvr : v = r
  · subst hvr
    rw [hroot]
    exact ⟨v, isLowestCommonAncestor_root_right hu, d,
      minWindow_root hE0 (by omega) (by omega)⟩
  have hu' : u ∈ cs.flatMap vertices := by
    rw [vertices_node, List.mem_cons] at hu
    exact hu.resolve_left hur
  have hv' : v ∈ cs.flatMap vertices := by
    rw [vertices_node, List.mem_cons] at hv
    exact hv.resolve_left hvr
  obtain ⟨c, hc, huc⟩ := List.mem_flatMap.mp hu'
  obtain ⟨cs₁, cs₂, rfl⟩ := List.append_of_mem hc
  obtain ⟨-, -, -, hvc, -, hc2, -⟩ := valid_node_split hvalid
  rw [List.flatMap_append, List.flatMap_cons, List.mem_append, List.mem_append] at hv'
  rcases hv' with hv1 | hvc' | hv2
  · -- `v` lies in an earlier child `c'`
    obtain ⟨c', hc', hvc'⟩ := List.mem_flatMap.mp hv1
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem hc'
    have hassoc : (as ++ c' :: bs) ++ c :: cs₂ = as ++ c' :: (bs ++ c :: cs₂) := by simp
    rw [hassoc] at hvalid ⊢
    have huL : u ∈ (bs ++ c :: cs₂).flatMap vertices :=
      List.mem_flatMap.mpr ⟨c, by simp, huc⟩
    obtain ⟨-, -, -, -, -, hc'2, -⟩ := valid_node_split hvalid
    obtain ⟨i, hi, hvi, hiu⟩ := exists_root_between d hvalid hvc' huL
    exact ⟨r, isLowestCommonAncestor_root_of_disjoint hvalid (by simp) (by simp) huc hvc'
      (fun x hx hx' => hc'2 x hx' (List.mem_flatMap.mpr ⟨c, by simp, hx⟩)), d,
      minWindow_root hi (by omega) (by omega)⟩
  · -- `u` and `v` lie in the same child `c`
    obtain ⟨w, hw, k, hk⟩ := ih c (by simp) (d + 1) u v hvc huc hvc'
    refine ⟨w, isLowestCommonAncestor_node_of_child hvalid (by simp) hw, k, ?_⟩
    have hlen : (depthTour (d + 1) c).length = (tour c).length := by
      rw [← map_fst_depthTour (d + 1) c, List.length_map]
    have hub := List.idxOf_lt_length_of_mem ((mem_tour_iff c u).mpr huc)
    have hvb := List.idxOf_lt_length_of_mem ((mem_tour_iff c v).mpr hvc')
    rw [idxOf_tour_child d hvalid huc, idxOf_tour_child d hvalid hvc', depthTour_node_split]
    have hmin : min ((tourPrefix d r cs₁).length + (tour c).idxOf u)
        ((tourPrefix d r cs₁).length + (tour c).idxOf v) =
        (tourPrefix d r cs₁).length + min ((tour c).idxOf u) ((tour c).idxOf v) := by omega
    have hmax : max ((tourPrefix d r cs₁).length + (tour c).idxOf u)
        ((tourPrefix d r cs₁).length + (tour c).idxOf v) =
        (tourPrefix d r cs₁).length + max ((tour c).idxOf u) ((tour c).idxOf v) := by omega
    rw [hmin, hmax]
    exact minWindow_append hk (by omega)
  · -- `v` lies in a later child
    obtain ⟨c', hc', hvc'⟩ := List.mem_flatMap.mp hv2
    obtain ⟨i, hi, hui, hiv⟩ := exists_root_between d hvalid huc hv2
    exact ⟨r, isLowestCommonAncestor_root_of_disjoint hvalid (by simp) (by simp [hc']) huc
      hvc' (fun x hx hx' => hc2 x hx (List.mem_flatMap.mpr ⟨c', hc', hx'⟩)), d,
      minWindow_root hi (by omega) (by omega)⟩

end Helpers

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
  intro E fu fv a b IsMinimum
  have hlen : (tour t).length = E.length := by
    rw [← map_fst_depthTour 0 t, List.length_map]
  obtain ⟨w, hw, k, ⟨i, hi, hai, hib, hiw⟩, hall⟩ := exists_minWindow t 0 u v hvalid hu hv
  refine ⟨hlen ▸ List.idxOf_lt_length_of_mem ((mem_tour_iff t u).mpr hu),
    hlen ▸ List.idxOf_lt_length_of_mem ((mem_tour_iff t v).mpr hv), w, hw,
    ⟨⟨i, hi⟩, hai, hib, fun j haj hjb => ?_⟩, ?_⟩
  · simp only [List.get_eq_getElem]
    rw [show E[i] = (w, k) from hiw]
    exact (hall j.val j.isLt haj hjb).1
  · rintro ⟨j, hj⟩ ⟨haj, hjb, hmin⟩
    have h1 := hmin ⟨i, hi⟩ hai hib
    simp only [List.get_eq_getElem] at h1 ⊢
    rw [show E[i] = (w, k) from hiw] at h1
    obtain ⟨h2, h3⟩ := hall j hj haj hjb
    exact h3 (le_antisymm h1 h2)

end Cslib.Algorithms.Lean.EulerTourTree.Tree
