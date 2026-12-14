/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ConvexColorings
import Mathlib.Tactic.NormNum

/-!
# Tests for the number of convex colorings of a rooted binary tree

The counts for the rooted binary trees with three and four leaves, of both shapes with four
leaves: they depend only on the number of leaves.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

namespace DomainsTest.Biology.ComputationalBiology.ConvexColorings

/-- The tree `(0, (1, 2))` with three leaves. -/
def three : PlaneTree ℕ := .node (.leaf 0) (.node (.leaf 1) (.leaf 2))

/-- The caterpillar `(0, (1, (2, 3)))` with four leaves. -/
def caterpillar : PlaneTree ℕ := .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))

/-- The balanced tree `((0, 1), (2, 3))` with four leaves. -/
def balanced : PlaneTree ℕ := .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

/-- A tree with three leaves has `C(4, 0) = 1`, `C(3, 1) = 3` and `C(2, 2) = 1` convex
colorings with one, two and three colors, and `F_5 = 5` in total. -/
example : convexColoringCount three 1 = 1 ∧ convexColoringCount three 2 = 3 ∧
    convexColoringCount three 3 = 1 ∧ convexColoringTotal three = 5 := by
  have h := convexColoringCount_eq_choose_and_total_eq_fib three 3 (by decide) (by decide)
    (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1 1 (by norm_num) (by norm_num)]
    decide
  · rw [h.1 2 (by norm_num) (by norm_num)]
    decide
  · rw [h.1 3 (by norm_num) (by norm_num)]
    decide
  · rw [h.2]
    decide

/-- Both trees with four leaves have `C(5, 1) = 5` convex colorings with two colors and
`F_7 = 13` in total, although their shapes differ. -/
example : convexColoringCount caterpillar 2 = 5 ∧ convexColoringCount balanced 2 = 5 ∧
    convexColoringTotal caterpillar = 13 ∧ convexColoringTotal balanced = 13 := by
  have hc := convexColoringCount_eq_choose_and_total_eq_fib caterpillar 4 (by decide)
    (by decide) (by norm_num)
  have hb := convexColoringCount_eq_choose_and_total_eq_fib balanced 4 (by decide) (by decide)
    (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc.1 2 (by norm_num) (by norm_num)]
    decide
  · rw [hb.1 2 (by norm_num) (by norm_num)]
    decide
  · rw [hc.2]
    decide
  · rw [hb.2]
    decide

end DomainsTest.Biology.ComputationalBiology.ConvexColorings
