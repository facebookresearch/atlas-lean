/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SortingReducesToPlanarConvexHull
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests of sorting by planar convex hulls

The four-point input `[3, -1, 2, 0]` exercises hull vertices, minimum-first ordering,
cycle existence and sorting through a rotated hull output with positive reported cost.

## Main results

* `CSLibExtTest.ComputerScience.SortingReducesToPlanarConvexHull.concreteSort` computes the sort.
* `CSLibExtTest.ComputerScience.SortingReducesToPlanarConvexHull.vertices` checks all lifts.
* `CSLibExtTest.ComputerScience.SortingReducesToPlanarConvexHull.minimumFirst` checks ordering.
* `CSLibExtTest.ComputerScience.SortingReducesToPlanarConvexHull.existsCycle` checks existence.
* `CSLibExtTest.ComputerScience.SortingReducesToPlanarConvexHull.rotatedCycle` checks a rotation.
* `CSLibExtTest.ComputerScience.SortingReducesToPlanarConvexHull.reduction` checks output and cost.

## References

D. G. Kirkpatrick and R. Seidel, "The ultimate planar convex hull
algorithm?", SIAM Journal on Computing 15(1) (1986), 287–299, §1 (Shamos's
observation), https://doi.org/10.1137/0215021; D. M. Mount, CMSC 754:
Computational Geometry, Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf.
-/

open Cslib.Algorithms.Lean.Geometry

namespace CSLibExtTest.ComputerScience.SortingReducesToPlanarConvexHull

private lemma concreteSort :
    ([3, -1, 2, 0] : List ℝ).mergeSort (· ≤ ·) = [-1, 0, 2, 3] := by
  rw [List.mergeSort_eq_insertionSort]
  norm_num [List.insertionSort_cons, List.insertionSort_nil,
    List.orderedInsert_cons, List.orderedInsert_nil]

private lemma vertices :
    planarHullVertices (([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset =
      (([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset := by
  classical
  exact (sortingReducesToPlanarConvexHull [3, -1, 2, 0] 4
    (by norm_num) (by decide) (by norm_num)).1

private lemma minimumFirst (out : List (ℝ × ℝ)) (a : ℝ × ℝ)
    (ha : a ∈ (([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset)
    (hm : ∀ p ∈ (([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset, a.1 ≤ p.1)
    (hh : out.head? = some a)
    (hc : IsHullCycle (([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset
      (convexHull ℝ (↑(([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset :
        Set (ℝ × ℝ))) out) :
    out.Pairwise (fun p q => p.1 < q.1) ∧ out.map Prod.fst = [-1, 0, 2, 3] := by
  classical
  have h := (sortingReducesToPlanarConvexHull [3, -1, 2, 0] 4
    (by norm_num) (by decide) (by norm_num)).2.1
  rw [vertices] at h
  simpa only [concreteSort] using h out a ha hm hh hc

private lemma existsCycle :
    ∃ out : List (ℝ × ℝ), ∃ a : ℝ × ℝ,
      out.head? = some a ∧ out.length = 4 ∧
      IsHullCycle (([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset
        (convexHull ℝ (↑(([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset :
          Set (ℝ × ℝ))) out ∧
      out.Pairwise (fun p q => p.1 < q.1) ∧ out.map Prod.fst = [-1, 0, 2, 3] := by
  classical
  have h := (sortingReducesToPlanarConvexHull [3, -1, 2, 0] 4
    (by norm_num) (by decide) (by norm_num)).2.2.1
  rw [vertices] at h
  obtain ⟨out, a, ha, hm, hh, hc, hl⟩ := h
  exact ⟨out, a, hh, hl, hc, minimumFirst out a ha hm hh hc⟩

private lemma rotatedCycle :
    IsHullCycle (([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset
      (convexHull ℝ (↑(([3, -1, 2, 0] : List ℝ).map fun x => (x, x ^ 2)).toFinset :
        Set (ℝ × ℝ))) [(2, 4), (3, 9), (-1, 1), (0, 0)] := by
  classical
  refine ⟨by norm_num, by ext p; norm_num; tauto, ?_⟩
  intro u v huv p hp
  simp only [List.tail_cons, List.head?_cons, Option.toList_some,
    List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    apply convexHull_min (t := {p : ℝ × ℝ | 0 ≤ planarTurn _ _ p}) ?_ ?_ hp
    · intro z hz
      norm_num at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        norm_num [planarTurn, Matrix.det_fin_two]
    · intro a ha b hb t w ht hw htw
      simp [planarTurn, Matrix.det_fin_two] at *
      nlinarith [mul_le_mul_of_nonneg_left ha ht, mul_le_mul_of_nonneg_left hb hw]

private lemma reduction :
    let hullAlg : List (ℝ × ℝ) → Cslib.Algorithms.Lean.TimeM ℕ (List (ℝ × ℝ)) :=
      fun _ => ⟨[(2, 4), (3, 9), (-1, 1), (0, 0)], 7⟩
    (sortViaHull hullAlg [3, -1, 2, 0]).ret = [-1, 0, 2, 3] ∧
      (sortViaHull hullAlg [3, -1, 2, 0]).time ≤ 39 ∧
      (sortViaHull hullAlg [3, -1, 2, 0]).time = 39 := by
  classical
  let hullAlg : List (ℝ × ℝ) → Cslib.Algorithms.Lean.TimeM ℕ (List (ℝ × ℝ)) :=
    fun _ => ⟨[(2, 4), (3, 9), (-1, 1), (0, 0)], 7⟩
  have h := (sortingReducesToPlanarConvexHull [3, -1, 2, 0] 4
    (by norm_num) (by decide) (by norm_num)).2.2.2
  rw [vertices] at h
  have hc := h hullAlg (fun _ => 7) rotatedCycle (by decide)
  constructor
  · simpa only [concreteSort] using hc.1
  · exact ⟨hc.2, rfl⟩

end CSLibExtTest.ComputerScience.SortingReducesToPlanarConvexHull
