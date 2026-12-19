/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BallTree
public import CSLibExt.Algorithms.Lean.DataStructures.KdTree
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exact nearest-neighbor search on kd-trees

This file adds a structurally recursive exact one-nearest-neighbor search over
`KdTree`, following the near-side-first traversal with split-plane pruning of
the AFP `KD_Tree` entry (`thys/KD_Tree/Nearest_Neighbors.thy`, function
`nearest_nbors` and lemmas `cutoff_r`/`cutoff_l`).

Points are vectors in `ℤ^d` and distance is the existing exact integer
squared Euclidean distance `BallTree.distSq`, so no real numbers or square
roots occur. Internal nodes store a split axis `a` and a split value `s`; the
search visits the side containing the query first and prunes the other side
when the squared split-plane distance `(q a - s)^2` already exceeds the best
squared distance found so far. Only the distance lower-bound argument is
ported from AFP: the tree datatype, the non-strict split invariant
(`KdTree.Valid`, which allows split-plane equality and duplicate points), and
the median-split builder are the existing Atlas ones.

## Main definitions

* `KdTree.nearestAux` is the accumulator search: given a tree, a query point,
  and an optional current best point, it returns the point of the tree or the
  accumulator closest to the query.
* `KdTree.nearest` runs the accumulator search with no initial candidate.

## Main results

* `KdTree.plane_le_distSq_of_le` and `KdTree.plane_le_distSq_of_ge` are the
  split-plane cutoff bounds: every point beyond the split plane is at least as
  far (in squared split-plane distance) as the plane itself.
* `KdTree.nearest_eq_none_iff`: the search returns `none` if and only if the
  tree stores no points.
* `KdTree.mem_of_nearest_eq_some`: a returned point is stored in the tree.
* `KdTree.nearest_min`: a returned point minimizes squared distance to the
  query among all stored points (ties are broken arbitrarily; no
  unique-winner claim is made).
* `KdTree.nearest_buildRoot_min`: the same guarantee for trees built with
  `KdTree.buildRoot`.

## Deferred

Top-k search, tie-label refinement toward a least-index classifier, dynamic
updates, and all complexity bounds are not proved here; no cost model is
carried.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

namespace KdTree

variable {d : Nat}

/-- **Squared split-plane distance lower bound, right side.** Let `a` be an
axis, `s` a split value, and `q, p ∈ ℤ^d` with `q a ≤ s ≤ p a`. Then the
squared split-plane distance `(q a - s)^2` is at most the squared distance
from `q` to `p`: the `a`-coordinate gap alone already forces it, since
`(q a - s)^2 ≤ (q a - p a)^2` and each squared coordinate gap is bounded by
the full squared-distance sum. -/
theorem plane_le_distSq_of_le {a : Fin d} {s : Int} {q p : Fin d → Int}
    (hqa : q a ≤ s) (hpa : s ≤ p a) :
    ((q a - s) ^ 2).toNat ≤ BallTree.distSq q p := by
  have hpow : (s - q a) ^ 2 ≤ (p a - q a) ^ 2 :=
    pow_le_pow_left₀ (by omega) (by omega) 2
  have hcoord : (q a - s) ^ 2 ≤ (q a - p a) ^ 2 := by
    have h1 : (q a - s) ^ 2 = (s - q a) ^ 2 := by ring
    have h2 : (q a - p a) ^ 2 = (p a - q a) ^ 2 := by ring
    omega
  have hsingle : (q a - p a) ^ 2 ≤ ∑ i, (q i - p i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (q i - p i))
      (Finset.mem_univ a)
  have hle : (q a - s) ^ 2 ≤ ∑ i, (q i - p i) ^ 2 :=
    le_trans hcoord hsingle
  have hnn : 0 ≤ (q a - s) ^ 2 := sq_nonneg _
  unfold BallTree.distSq
  omega

/-- **Squared split-plane distance lower bound, left side.** Let `a` be an
axis, `s` a split value, and `q, p ∈ ℤ^d` with `p a ≤ s ≤ q a`. Then the
squared split-plane distance `(q a - s)^2` is at most the squared distance
from `q` to `p`. -/
theorem plane_le_distSq_of_ge {a : Fin d} {s : Int} {q p : Fin d → Int}
    (hqa : s ≤ q a) (hpa : p a ≤ s) :
    ((q a - s) ^ 2).toNat ≤ BallTree.distSq q p := by
  have hcoord : (q a - s) ^ 2 ≤ (q a - p a) ^ 2 :=
    pow_le_pow_left₀ (by omega) (by omega) 2
  have hsingle : (q a - p a) ^ 2 ≤ ∑ i, (q i - p i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (q i - p i))
      (Finset.mem_univ a)
  have hle : (q a - s) ^ 2 ≤ ∑ i, (q i - p i) ^ 2 :=
    le_trans hcoord hsingle
  have hnn : 0 ≤ (q a - s) ^ 2 := sq_nonneg _
  unfold BallTree.distSq
  omega

/--
**Accumulator nearest-neighbor search of a kd-tree.** Let `δ(x, y)` be the
squared distance from `x` to `y` in `ℤ^d`. For a kd-tree `t`, a query point
`q ∈ ℤ^d`, and an optional current best point `best`, the accumulator search
is defined by recursion on `t`. For the empty tree it is `best`. For a leaf
`p` it is `p` when there is no candidate, otherwise the closer of `p` and the
candidate to `q` (keeping the candidate on ties). For a split node with axis
`a`, split value `s`, and children `L` and `R`, the search first recurses
into the near child (the left one when `q a ≤ s`, the right one otherwise)
with `best`, giving `best'`; it then recurses into the far child with `best'`
unless `best'` is a point strictly closer to `q` than the split plane (that
is, `δ(q, b) < (q a - s)^2`), in which case the far child cannot improve on
`best'` and is pruned. On split-plane equality the far child is always
searched.

When the tree satisfies the kd invariant, the result is a point of the tree
or the accumulator minimizing `δ(q, ·)` over both.
-/
def nearestAux : KdTree d → (Fin d → Int) → Option (Fin d → Int) →
    Option (Fin d → Int)
  | .empty, _, best => best
  | .leaf p, _, none => some p
  | .leaf p, q, some b =>
      if BallTree.distSq q p < BallTree.distSq q b then some p else some b
  | .node a s left right, q, best =>
      if q a ≤ s then
        match left.nearestAux q best with
        | none => right.nearestAux q none
        | some b =>
            if ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b then
              right.nearestAux q (some b)
            else some b
      else
        match right.nearestAux q best with
        | none => left.nearestAux q none
        | some b =>
            if ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b then
              left.nearestAux q (some b)
            else some b

/-- **Accumulator search of the empty kd-tree.** The search of the empty tree
is the incoming candidate. -/
@[simp]
theorem nearestAux_empty (q : Fin d → Int) (best : Option (Fin d → Int)) :
    (KdTree.empty : KdTree d).nearestAux q best = best :=
  rfl

/-- **Accumulator search of a kd-tree leaf without candidate.** The search of
a leaf with no incoming candidate returns the leaf point. -/
@[simp]
theorem nearestAux_leaf_none (p q : Fin d → Int) :
    (KdTree.leaf p).nearestAux q none = some p :=
  rfl

/-- **Accumulator search of a kd-tree leaf with candidate.** The search of a
leaf holding `p` with incoming candidate `b` returns whichever of `p` and `b`
is closer to the query, keeping `b` on ties. -/
theorem nearestAux_leaf_some (p q b : Fin d → Int) :
    (KdTree.leaf p).nearestAux q (some b) =
      if BallTree.distSq q p < BallTree.distSq q b then some p else some b :=
  rfl

/-- **Accumulator search of a kd-tree split node.** At a split node the search
recurses into the near child first (the left one when `q a ≤ s`), then
recurses into the far child unless the near result is strictly closer to the
query than the split plane. -/
theorem nearestAux_node (a : Fin d) (s : Int) (left right : KdTree d)
    (q : Fin d → Int) (best : Option (Fin d → Int)) :
    (KdTree.node a s left right).nearestAux q best =
      if q a ≤ s then
        match left.nearestAux q best with
        | none => right.nearestAux q none
        | some b =>
            if ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b then
              right.nearestAux q (some b)
            else some b
      else
        match right.nearestAux q best with
        | none => left.nearestAux q none
        | some b =>
            if ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b then
              left.nearestAux q (some b)
            else some b :=
  rfl

/-- **Accumulator search finds nothing exactly when there is nothing.** The
accumulator search of a tree returns `none` if and only if both the tree and
the incoming candidate are empty. -/
theorem nearestAux_eq_none_iff {t : KdTree d} {q : Fin d → Int}
    {best : Option (Fin d → Int)} :
    t.nearestAux q best = none ↔ t.toList ++ best.toList = [] := by
  induction t generalizing best with
  | empty =>
      simp only [nearestAux_empty, toList_empty, List.nil_append]
      cases best <;> simp [Option.toList]
  | leaf p =>
      cases best with
      | none => simp [Option.toList]
      | some b =>
          rw [nearestAux_leaf_some]
          split <;> simp [Option.toList]
  | node a s left right ihLeft ihRight =>
      rw [nearestAux_node, toList_node]
      by_cases hle : q a ≤ s
      · rw [ite_eq_left hle]
        cases hnear : left.nearestAux q best with
        | none =>
            dsimp only
            rw [ihRight]
            have hL := ihLeft.mp hnear
            obtain ⟨hl, hb⟩ := List.append_eq_nil_iff.mp hL
            rw [hl, hb]
            simp [Option.toList]
        | some b =>
            dsimp only
            have hL : left.toList ++ best.toList ≠ [] := by
              intro hcon
              rw [ihLeft.mpr hcon] at hnear
              simp at hnear
            have hRhs : left.toList ++ right.toList ++ best.toList ≠ [] := by
              intro hcon
              obtain ⟨hlr, hb⟩ := List.append_eq_nil_iff.mp hcon
              obtain ⟨hl, _⟩ := List.append_eq_nil_iff.mp hlr
              exact hL (by simp [hl, hb])
            by_cases hcut : ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b
            · rw [ite_eq_left hcut, ihRight]
              simp only [Option.toList]
              have hFar : right.toList ++ [b] ≠ [] := by simp
              exact iff_of_false hFar hRhs
            · rw [ite_eq_right hcut]
              exact iff_of_false (by simp) hRhs
      · rw [ite_eq_right hle]
        cases hnear : right.nearestAux q best with
        | none =>
            dsimp only
            rw [ihLeft]
            have hR := ihRight.mp hnear
            obtain ⟨hr, hb⟩ := List.append_eq_nil_iff.mp hR
            rw [hr, hb]
            simp [Option.toList]
        | some b =>
            dsimp only
            have hR : right.toList ++ best.toList ≠ [] := by
              intro hcon
              rw [ihRight.mpr hcon] at hnear
              simp at hnear
            have hRhs : left.toList ++ right.toList ++ best.toList ≠ [] := by
              intro hcon
              obtain ⟨hlr, hb⟩ := List.append_eq_nil_iff.mp hcon
              obtain ⟨_, hr⟩ := List.append_eq_nil_iff.mp hlr
              exact hR (by simp [hr, hb])
            by_cases hcut : ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b
            · rw [ite_eq_left hcut, ihLeft]
              simp only [Option.toList]
              have hFar : left.toList ++ [b] ≠ [] := by simp
              exact iff_of_false hFar hRhs
            · rw [ite_eq_right hcut]
              exact iff_of_false (by simp) hRhs

/-- **Accumulator search returns a tree or candidate point.** If the
accumulator search returns `r`, then `r` is stored in the tree or is the
incoming candidate. -/
theorem mem_of_nearestAux_eq_some {t : KdTree d} {q : Fin d → Int}
    {best : Option (Fin d → Int)} {r : Fin d → Int} :
    t.nearestAux q best = some r → r ∈ t.toList ++ best.toList := by
  induction t generalizing best r with
  | empty =>
      intro hr
      simp only [nearestAux_empty] at hr
      subst hr
      simp [Option.toList]
  | leaf p =>
      intro hr
      cases best with
      | none =>
          simp only [nearestAux_leaf_none] at hr
          simp only [Option.some.injEq] at hr
          subst hr
          simp [Option.toList]
      | some b =>
          rw [nearestAux_leaf_some] at hr
          split at hr
          · simp only [Option.some.injEq] at hr
            subst hr
            simp [Option.toList]
          · simp only [Option.some.injEq] at hr
            subst hr
            simp [Option.toList]
  | node a s left right ihLeft ihRight =>
      intro hr
      rw [nearestAux_node] at hr
      rw [toList_node] at ⊢
      by_cases hle : q a ≤ s
      · rw [ite_eq_left hle] at hr
        cases hnear : left.nearestAux q best with
        | none =>
            simp only [hnear] at hr
            have hm := ihRight hr
            simp only [Option.toList, List.append_nil] at hm
            exact List.mem_append.mpr (Or.inl
              (List.mem_append.mpr (Or.inr hm)))
        | some b =>
            simp only [hnear] at hr
            have hbmem := ihLeft hnear
            by_cases hcut : ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b
            · rw [ite_eq_left hcut] at hr
              have hm := ihRight hr
              simp only [Option.toList] at hm
              rw [List.mem_append] at hm
              rcases hm with hmr | hmb
              · exact List.mem_append.mpr (Or.inl
                  (List.mem_append.mpr (Or.inr hmr)))
              · simp only [List.mem_singleton] at hmb
                subst hmb
                simp only [List.mem_append] at hbmem ⊢
                rcases hbmem with hbl | hbb
                · exact Or.inl (Or.inl hbl)
                · exact Or.inr hbb
            · rw [ite_eq_right hcut] at hr
              simp only [Option.some.injEq] at hr
              subst hr
              simp only [List.mem_append] at hbmem ⊢
              rcases hbmem with hbl | hbb
              · exact Or.inl (Or.inl hbl)
              · exact Or.inr hbb
      · rw [ite_eq_right hle] at hr
        cases hnear : right.nearestAux q best with
        | none =>
            simp only [hnear] at hr
            have hm := ihLeft hr
            simp only [Option.toList, List.append_nil] at hm
            exact List.mem_append.mpr (Or.inl
              (List.mem_append.mpr (Or.inl hm)))
        | some b =>
            simp only [hnear] at hr
            have hbmem := ihRight hnear
            by_cases hcut : ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b
            · rw [ite_eq_left hcut] at hr
              have hm := ihLeft hr
              simp only [Option.toList] at hm
              rw [List.mem_append] at hm
              rcases hm with hml | hmb
              · exact List.mem_append.mpr (Or.inl
                  (List.mem_append.mpr (Or.inl hml)))
              · simp only [List.mem_singleton] at hmb
                subst hmb
                simp only [List.mem_append] at hbmem ⊢
                rcases hbmem with hbr | hbb
                · exact Or.inl (Or.inr hbr)
                · exact Or.inr hbb
            · rw [ite_eq_right hcut] at hr
              simp only [Option.some.injEq] at hr
              subst hr
              simp only [List.mem_append] at hbmem ⊢
              rcases hbmem with hbr | hbb
              · exact Or.inl (Or.inr hbr)
              · exact Or.inr hbb

/-- **Chaining near-side and far-side minima.** If `b'` minimizes squared
distance to `q` over `lPts ++ bestPts` and `r` minimizes it over
`rPts ++ [b']`, then `r` minimizes it over `lPts ++ rPts ++ bestPts`. -/
private theorem search_min {q : Fin d → Int}
    {lPts rPts bestPts : List (Fin d → Int)} {b' r : Fin d → Int}
    (hb'min : ∀ p ∈ lPts ++ bestPts,
      BallTree.distSq q b' ≤ BallTree.distSq q p)
    (hrmin : ∀ p ∈ rPts ++ [b'],
      BallTree.distSq q r ≤ BallTree.distSq q p)
    (p : Fin d → Int) (hp : p ∈ lPts ++ rPts ++ bestPts) :
    BallTree.distSq q r ≤ BallTree.distSq q p := by
  have hrb : BallTree.distSq q r ≤ BallTree.distSq q b' :=
    hrmin b' (List.mem_append.mpr (Or.inr (by simp)))
  simp only [List.mem_append] at hp
  rcases hp with (hpl | hpr) | hpb
  · exact le_trans hrb (hb'min p (List.mem_append.mpr (Or.inl hpl)))
  · exact hrmin p (List.mem_append.mpr (Or.inl hpr))
  · exact le_trans hrb (hb'min p (List.mem_append.mpr (Or.inr hpb)))

/-- **Pruning preserves minima.** If `b'` minimizes squared distance to `q`
over `lPts ++ bestPts` and is no farther from `q` than any point of `rPts`,
then `b'` minimizes it over `lPts ++ rPts ++ bestPts`. -/
private theorem prune_min {q : Fin d → Int}
    {lPts rPts bestPts : List (Fin d → Int)} {b' : Fin d → Int}
    (hb'min : ∀ p ∈ lPts ++ bestPts,
      BallTree.distSq q b' ≤ BallTree.distSq q p)
    (hfar : ∀ p ∈ rPts, BallTree.distSq q b' ≤ BallTree.distSq q p)
    (p : Fin d → Int) (hp : p ∈ lPts ++ rPts ++ bestPts) :
    BallTree.distSq q b' ≤ BallTree.distSq q p := by
  simp only [List.mem_append] at hp
  rcases hp with (hpl | hpr) | hpb
  · exact hb'min p (List.mem_append.mpr (Or.inl hpl))
  · exact hfar p hpr
  · exact hb'min p (List.mem_append.mpr (Or.inr hpb))

/-- **Accumulator search returns a closest point.** Let `t` be a valid
kd-tree, `q` a query point, and `best` an incoming candidate. If the
accumulator search returns `r`, then `r` minimizes squared distance to `q`
among all points stored in `t` and the candidate. -/
theorem nearestAux_min {t : KdTree d} (h : t.Valid) (q : Fin d → Int)
    (best : Option (Fin d → Int)) (r : Fin d → Int) :
    t.nearestAux q best = some r →
    ∀ p ∈ t.toList ++ best.toList,
      BallTree.distSq q r ≤ BallTree.distSq q p := by
  induction t generalizing best r with
  | empty =>
      intro hr
      simp only [nearestAux_empty] at hr
      subst hr
      simp only [toList_empty, List.nil_append]
      intro p hp
      simp only [Option.toList, List.mem_singleton] at hp
      subst hp
      exact le_refl _
  | leaf p =>
      intro hr
      cases best with
      | none =>
          simp only [nearestAux_leaf_none] at hr
          simp only [Option.some.injEq] at hr
          subst hr
          intro p' hp'
          simp only [toList_leaf, Option.toList, List.append_nil,
            List.mem_singleton] at hp'
          subst hp'
          exact le_refl _
      | some b =>
          rw [nearestAux_leaf_some] at hr
          split at hr
          · simp only [Option.some.injEq] at hr
            subst hr
            intro p' hp'
            simp only [toList_leaf, Option.toList, List.mem_append,
              List.mem_singleton] at hp'
            cases hp' with
            | inl h =>
                simp only [h]
                exact le_refl _
            | inr h =>
                rw [h]
                exact le_of_lt ‹BallTree.distSq q p < BallTree.distSq q b›
          · simp only [Option.some.injEq] at hr
            subst hr
            intro p' hp'
            simp only [toList_leaf, Option.toList, List.mem_append,
              List.mem_singleton] at hp'
            have hnge : ¬ BallTree.distSq q p < BallTree.distSq q b :=
              ‹¬ BallTree.distSq q p < BallTree.distSq q b›
            cases hp' with
            | inl h =>
                rw [h]
                exact le_of_not_gt hnge
            | inr h =>
                simp only [h]
                exact le_refl _
  | node a s left right ihLeft ihRight =>
      cases h with
      | node hLeft hRight hL hR =>
          intro hr
          rw [nearestAux_node] at hr
          rw [toList_node] at ⊢
          by_cases hle : q a ≤ s
          · rw [ite_eq_left hle] at hr
            cases hnear : left.nearestAux q best with
            | none =>
                simp only [hnear] at hr
                have hempty := (nearestAux_eq_none_iff (t := left)).mp hnear
                obtain ⟨hne, hbe⟩ := List.append_eq_nil_iff.mp hempty
                have hrmin := ihRight hRight _ _ hr
                simp only [Option.toList, List.append_nil] at hrmin
                intro p hp
                rw [hne, hbe] at hp
                simp only [List.nil_append, List.append_nil] at hp
                exact hrmin p hp
            | some b =>
                simp only [hnear] at hr
                have hb'min := ihLeft hLeft _ _ hnear
                by_cases hcut : ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b
                · rw [ite_eq_left hcut] at hr
                  have hrmin := ihRight hRight _ _ hr
                  simp only [Option.toList] at hrmin
                  intro p hp
                  exact search_min (lPts := left.toList)
                    (rPts := right.toList) (bestPts := best.toList)
                    hb'min hrmin p hp
                · rw [ite_eq_right hcut] at hr
                  simp only [Option.some.injEq] at hr
                  subst hr
                  have hlt : BallTree.distSq q b < ((q a - s) ^ 2).toNat :=
                    lt_of_not_ge hcut
                  have hfar : ∀ p ∈ right.toList,
                      BallTree.distSq q b ≤ BallTree.distSq q p := by
                    intro p hp
                    exact le_trans (le_of_lt hlt)
                      (plane_le_distSq_of_le hle (hR p hp))
                  intro p hp
                  exact prune_min (lPts := left.toList)
                    (rPts := right.toList) (bestPts := best.toList)
                    hb'min hfar p hp
          · rw [ite_eq_right hle] at hr
            have hge : s ≤ q a := le_of_not_ge hle
            cases hnear : right.nearestAux q best with
            | none =>
                simp only [hnear] at hr
                have hempty := (nearestAux_eq_none_iff (t := right)).mp hnear
                obtain ⟨hre, hbe⟩ := List.append_eq_nil_iff.mp hempty
                have hrmin := ihLeft hLeft _ _ hr
                simp only [Option.toList, List.append_nil] at hrmin
                intro p hp
                rw [hre, hbe] at hp
                simp only [List.append_nil] at hp
                exact hrmin p hp
            | some b =>
                simp only [hnear] at hr
                have hb'min := ihRight hRight _ _ hnear
                by_cases hcut : ((q a - s) ^ 2).toNat ≤ BallTree.distSq q b
                · rw [ite_eq_left hcut] at hr
                  have hrmin := ihLeft hLeft _ _ hr
                  simp only [Option.toList] at hrmin
                  intro p hp
                  have hrb : BallTree.distSq q r ≤ BallTree.distSq q b :=
                    hrmin b (List.mem_append.mpr (Or.inr (by simp)))
                  simp only [List.mem_append] at hp
                  rcases hp with (hpl | hpr) | hpb
                  · exact hrmin p (List.mem_append.mpr (Or.inl hpl))
                  · exact le_trans hrb
                      (hb'min p (List.mem_append.mpr (Or.inl hpr)))
                  · exact le_trans hrb
                      (hb'min p (List.mem_append.mpr (Or.inr hpb)))
                · rw [ite_eq_right hcut] at hr
                  simp only [Option.some.injEq] at hr
                  subst hr
                  have hlt : BallTree.distSq q b < ((q a - s) ^ 2).toNat :=
                    lt_of_not_ge hcut
                  have hfar : ∀ p ∈ left.toList,
                      BallTree.distSq q b ≤ BallTree.distSq q p := by
                    intro p hp
                    exact le_trans (le_of_lt hlt)
                      (plane_le_distSq_of_ge hge (hL p hp))
                  intro p hp
                  simp only [List.mem_append] at hp
                  rcases hp with (hpl | hpr) | hpb
                  · exact hfar p hpl
                  · exact hb'min p (List.mem_append.mpr (Or.inl hpr))
                  · exact hb'min p (List.mem_append.mpr (Or.inr hpb))

/-- **Nearest-neighbor search of a kd-tree.** For a kd-tree `t` over `ℤ^d`
and a query point `q ∈ ℤ^d`, this runs the accumulator search with no initial
candidate, returning an optional point of the tree. -/
def nearest (t : KdTree d) (q : Fin d → Int) : Option (Fin d → Int) :=
  t.nearestAux q none

/-- **Nearest-neighbor search of the empty kd-tree.** The search of a tree
with no leaves returns `none`. -/
@[simp]
theorem nearest_empty (q : Fin d → Int) :
    (KdTree.empty : KdTree d).nearest q = none :=
  rfl

/-- **Nearest-neighbor search of a kd-tree leaf.** The search of a leaf
returns its point. -/
@[simp]
theorem nearest_leaf (p q : Fin d → Int) :
    (KdTree.leaf p).nearest q = some p :=
  rfl

/-- **Nearest-neighbor search finds nothing exactly for empty trees.** The
search of a tree returns `none` if and only if the tree stores no points. -/
theorem nearest_eq_none_iff {t : KdTree d} {q : Fin d → Int} :
    t.nearest q = none ↔ t.toList = [] := by
  unfold nearest
  rw [nearestAux_eq_none_iff]
  simp [Option.toList]

/-- **Nearest-neighbor search returns a stored point.** If the search of a
tree returns `r`, then `r` is one of the points stored in the tree. -/
theorem mem_of_nearest_eq_some {t : KdTree d} {q r : Fin d → Int}
    (hr : t.nearest q = some r) : r ∈ t.toList := by
  simp only [nearest] at hr
  have h := mem_of_nearestAux_eq_some hr
  simpa [Option.toList] using h

/-- **Nearest-neighbor search returns a closest stored point.** Let `t` be a
valid kd-tree and `q` a query point. If the search returns `r`, then `r` is
stored in `t` and minimizes squared distance to `q` among all stored points.
Ties are broken arbitrarily: no claim is made about which minimizer is
returned. -/
theorem nearest_min {t : KdTree d} (h : t.Valid) {q r : Fin d → Int}
    (hr : t.nearest q = some r) (p : Fin d → Int) (hp : p ∈ t.toList) :
    BallTree.distSq q r ≤ BallTree.distSq q p := by
  simp only [nearest] at hr
  have hmin := nearestAux_min h q none r hr
  exact hmin p (by simpa [Option.toList] using hp)

/-- **Nearest-neighbor search of a built tree is empty exactly for empty
input.** For `d ≥ 1`, the search of the tree built from `pts` starting at
axis `0` returns `none` if and only if `pts` is empty. -/
theorem nearest_buildRoot_eq_none_iff [NeZero d] (pts : List (Fin d → Int))
    (q : Fin d → Int) :
    (buildRoot pts).nearest q = none ↔ pts = [] := by
  rw [nearest_eq_none_iff]
  constructor
  · intro h
    have hperm := toList_buildRoot_perm pts
    rw [h] at hperm
    have hlen := hperm.length_eq
    simp only [List.length_nil] at hlen
    exact List.length_eq_zero_iff.mp hlen.symm
  · intro h
    subst h
    have hlen := (toList_buildRoot_perm ([] : List (Fin d → Int))).length_eq
    simp only [List.length_nil] at hlen
    exact List.length_eq_zero_iff.mp hlen

/-- **Nearest-neighbor search of a built tree returns an input point.** For
`d ≥ 1`, if the search of the tree built from `pts` starting at axis `0`
returns `r`, then `r` occurs in `pts`. -/
theorem mem_of_nearest_buildRoot_eq_some [NeZero d] {pts : List (Fin d → Int)}
    {q r : Fin d → Int} (hr : (buildRoot pts).nearest q = some r) :
    r ∈ pts :=
  (toList_buildRoot_perm pts).mem_iff.mp (mem_of_nearest_eq_some hr)

/-- **Nearest-neighbor search of a built tree returns a closest input
point.** For `d ≥ 1`, if the search of the tree built from `pts` starting at
axis `0` returns `r`, then `r` minimizes squared distance to `q` among all
points of `pts`. -/
theorem nearest_buildRoot_min [NeZero d] {pts : List (Fin d → Int)}
    {q r : Fin d → Int} (hr : (buildRoot pts).nearest q = some r)
    (p : Fin d → Int) (hp : p ∈ pts) :
    BallTree.distSq q r ≤ BallTree.distSq q p :=
  nearest_min (valid_buildRoot pts) hr p
    ((toList_buildRoot_perm pts).mem_iff.mpr hp)

end KdTree

end Cslib.Algorithms.Lean
