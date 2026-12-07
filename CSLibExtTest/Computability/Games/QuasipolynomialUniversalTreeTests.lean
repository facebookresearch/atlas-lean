/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.QuasipolynomialUniversalTree

/-!
# Tests for quasipolynomial universal trees

* The recurrence gives `f(1, h) = 1`, `f(2, 2) = 3` and `f(5, 2) = 11`, the size of the
  `(5, 2)`-universal tree that Fearnley and Fijalkow draw in Figure 2.6 (*Games on Graphs*,
  Chapter 2, numbering of arXiv:2305.10546v2, p. 82), against `25` for the complete tree; the
  bound gives `11 ≤ 5 * C(3, 2) = 15`.
* At height `1` the tree for `3` is a root with `3` leaves.
* A tree of size `5` and height `2` embeds into `quasipolyTree 5 2`, by the theorem.
* `f(0, 1) = 0` is no size of a tree of height `1`: such a tree has a leaf.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Games.QuasipolynomialUniversalTreeTests

open Cslib.UniversalTreeWanted

/-- With one leaf the recurrence gives `1` at every height. -/
example (h : ℕ) : quasipolyTreeSize 1 h = 1 := by
  induction h with
  | zero => exact quasipolyTreeSize_zero_right 1
  | succ h ih => simpa [quasipolyTreeSize_succ_succ, quasipolyTreeSize_zero_succ] using ih

/-- `f(2, 2) = f(2, 1) + f(1, 2) + f(0, 2) = 2 + 1 + 0`. -/
theorem quasipolyTreeSize_two_two : quasipolyTreeSize 2 2 = 3 := by
  rw [quasipolyTreeSize_succ_succ, quasipolyTreeSize_one]
  simp [quasipolyTreeSize_succ_succ, quasipolyTreeSize_zero_succ, quasipolyTreeSize_zero_right]

/-- `f(5, 2) = f(5, 1) + f(2, 2) + f(2, 2) = 5 + 3 + 3`. -/
theorem quasipolyTreeSize_five_two : quasipolyTreeSize 5 2 = 11 := by
  rw [quasipolyTreeSize_succ_succ, quasipolyTreeSize_one]
  simp [quasipolyTreeSize_two_two]

/-- The tree for `5` and `2` has `11` leaves, the complete tree `25`. -/
example : (quasipolyTree 5 2).size = 11 ∧ (completeTree 5 2).size = 25 :=
  ⟨(size_quasipolyTree 2 5).trans quasipolyTreeSize_five_two,
    (complete_tree_universal (by decide)).2.2⟩

/-- The bound of the theorem at `n = 5`, `h = 2`: `11 ≤ 5 * C(3, 2) = 15`. -/
example : quasipolyTreeSize 5 2 ≤ 15 := by
  have h := (quasipolynomial_universal_tree (n := 5) (h := 2) (by decide) (by decide)).2.1
  have hlog : Nat.log 2 5 = 2 := by decide
  rw [hlog] at h
  simpa [Nat.choose] using h

/-- At height `1` the tree for `3` is a root with `3` leaves. -/
example : quasipolyTree 3 1 = .node [.leaf, .leaf, .leaf] := by
  simp [quasipolyTree_succ, quasipolyTree_zero, quasipolyChildren_succ, quasipolyChildren_zero]

/-- The tree `[[•, •], [•, •, •]]` of size `5` and height `2`. -/
abbrev sampleTree : Tree := .node [.node [.leaf, .leaf], .node [.leaf, .leaf, .leaf]]

theorem sampleTree_hasHeight : HasHeight sampleTree 2 := by
  refine .node (by simp) fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    exact .node (by simp) fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> exact .leaf

/-- It embeds into `quasipolyTree 5 2`, by the theorem. -/
example : Embeds sampleTree (quasipolyTree 5 2) :=
  embeds_quasipolyTree_of_size_le 2 sampleTree_hasHeight (by simp [Tree.size])

/-- The theorem's tree for `5` and `2` is `(5, 2)`-universal, of height `2` and size `11`. -/
example : ∃ T : Tree, HasHeight T 2 ∧ IsUniversal 5 2 T ∧ T.size = 11 := by
  obtain ⟨T, hT, hu, hs⟩ := (quasipolynomial_universal_tree (n := 5) (h := 2) (by decide)
    (by decide)).1
  exact ⟨T, hT, hu, hs.trans quasipolyTreeSize_five_two⟩

/-- `f(0, 1) = 0`, but every tree of height `1` has a leaf: `f(0, h)` is no size of a tree. -/
example : quasipolyTreeSize 0 1 = 0 ∧ ∀ t : Tree, HasHeight t 1 → 0 < t.size :=
  ⟨quasipolyTreeSize_zero_succ 0, fun _ ht => ht.size_pos⟩

#print axioms quasipolynomial_universal_tree

end CSLibExtTest.Computability.Games.QuasipolynomialUniversalTreeTests
