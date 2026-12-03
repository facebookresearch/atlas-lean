/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree

/-!
# Braun-tree API tests

Public-API contracts exercised as theorem applications (no reduction
needed): the ADT discharge `pq_spec` fields, the step-counting time
bounds, and the logarithmic-height bound, on concrete small trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTreeAPITests

open BraunTree

/-- `T_insert` is at most the height plus one. -/
example : T_insert 3 (insert 2 (Tree.Leaf : Tree ℕ)) ≤
    height (insert 2 (Tree.Leaf : Tree ℕ)) + 1 :=
  T_insert_le 3 _

/-- `T_delLeft` is at most the height. -/
example : T_delLeft (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) ≤
    height (Tree.Node Tree.Leaf 1
      (Tree.Node Tree.Leaf 2 Tree.Leaf)) :=
  T_delLeft_le (by simp)

/-- `T_siftDown` is at most the max height plus one. -/
example : T_siftDown (Tree.Node Tree.Leaf 2 Tree.Leaf) 1
    Tree.Leaf ≤
    max (height (Tree.Node Tree.Leaf 2 Tree.Leaf))
      (height (Tree.Leaf : Tree ℕ)) + 1 :=
  T_siftDown_le (by simp [braun, size])

/-- `T_delMin` is at most twice the height. -/
example : T_delMin (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) ≤
    2 * height (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) :=
  T_delMin_le (braun_insert 2 (braun_insert 1 trivial))

/-- Braun trees have logarithmic height. -/
example : 2 ^ height (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) ≤
    2 * size (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) + 1 :=
  braun_height_bound (braun_insert 2 (braun_insert 1 trivial))

/-- The deleted element is the minimum (`getMin` form). -/
example : ∃ a, getMin (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) = some a ∧
    msetTree (delMin (insert 2 (insert 1 (Tree.Leaf : Tree ℕ)))) =
    msetTree (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) - {a} :=
  mset_delMin_getMin (braun_insert 2 (braun_insert 1 trivial)) (by simp [BraunTree.insert])

/-- `delLeft` removes exactly one element (minus form). -/
example : 1 ∈ msetTree (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) ∧
    msetTree (Tree.Node Tree.Leaf 2 Tree.Leaf) =
    msetTree (Tree.Node Tree.Leaf 1
      (Tree.Node Tree.Leaf 2 Tree.Leaf)) - {1} :=
  delLeft_mset_sub (by decide)

/-- `isEmpty` is the emptiness test: `pq_spec`'s emptiness field. -/
example : ∀ (t : Tree ℕ), isEmpty t = true ↔ msetTree t = 0 := by
  obtain ⟨_, _, _, _, _, _, hEmpty⟩ := pq_spec (α := ℕ)
  exact hEmpty

end Cslib.Algorithms.Lean.BraunTreeAPITests
