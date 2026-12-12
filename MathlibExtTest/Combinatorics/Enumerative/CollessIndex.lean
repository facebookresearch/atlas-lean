/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CollessIndex

/-!
# Examples for the Colless index

The two four-leaf shapes distinguish the raw index from a function of the leaf count and
from a count of unequal splits. Equal child sizes only settle the contribution of the root.
-/

namespace MathlibExtTest.CollessIndex

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree

private abbrev taxa : Finset ℕ := {0, 1, 2, 3}

private def balanced : PlaneTree.On taxa :=
  ⟨node (node (leaf 0) (leaf 1)) (node (leaf 2) (leaf 3)), by decide⟩

private def caterpillar : PlaneTree.On taxa :=
  ⟨node (leaf 0) (node (leaf 1) (node (leaf 2) (leaf 3))), by decide⟩

-- The singleton is already fully symmetric, at depth zero.
example : RootedBinaryTree.collessIndex (X := ({7} : Finset ℕ)) ⟦⟨leaf 7, rfl⟩⟧ = 0 := rfl

example : RootedBinaryTree.AllLeavesAtDepth (X := ({7} : Finset ℕ)) ⟦⟨leaf 7, rfl⟩⟧ 0 :=
  AllLeavesAtDepth.leaf 7

-- Both are genuine trees on exactly the same four taxa.
example : RootedBinaryTree.collessIndex (X := taxa) ⟦balanced⟧ = 0 := by decide

example : RootedBinaryTree.AllLeavesAtDepth (X := taxa) ⟦balanced⟧ 2 :=
  AllLeavesAtDepth.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

example : caterpillar.val.balanceValues = {2, 1, 0} := by decide

example : RootedBinaryTree.collessIndex (X := taxa) ⟦caterpillar⟧ = 3 := by decide

example : ¬ ∃ k, RootedBinaryTree.AllLeavesAtDepth (X := taxa) ⟦caterpillar⟧ k := by
  rintro ⟨k, hk⟩
  have hz := (RootedBinaryTree.allLeavesAtDepth_mk caterpillar k).mp hk |>.collessIndex_eq_zero
  exact (by decide : caterpillar.val.collessIndex ≠ 0) hz

-- Equal root sizes (4 and 4), but the right child contributes three.
example : (node balanced.val caterpillar.val).collessIndex = 3 := by decide

-- Even collapsing all labels in a drawing does not collapse distinct leaf occurrences.
example : (caterpillar.val.relabel (fun _ ↦ ())).collessIndex = 3 := by decide

-- On the quotient we can rename the four distinct taxa, rather than just erasing drawing labels.
example : (RootedBinaryTree.relabel (X := taxa) ⟨Nat.succ, Nat.succ_injective⟩
    ⟦caterpillar⟧).collessIndex = 3 := by decide

-- Joining a singleton to a three-leaf tree exercises the absolute difference in the smaller-first
-- order, in which truncated subtraction would incorrectly contribute zero at the new root.
private def three : PlaneTree.On ({1, 2, 3} : Finset ℕ) :=
  ⟨node (leaf 1) (node (leaf 2) (leaf 3)), by decide⟩

example : (RootedBinaryTree.join (X := ({0} : Finset ℕ)) (Y := {1, 2, 3}) (by decide)
    ⟦⟨leaf 0, rfl⟩⟧ ⟦three⟧).collessIndex = 3 := by decide

-- A swap strictly below the root, where the child sizes are different.
example (a b c d : ℕ) :
    (node (leaf a) (node (leaf b) (node (leaf c) (leaf d)))).collessIndex =
      (node (leaf a) (node (node (leaf c) (leaf d)) (leaf b))).collessIndex :=
  (Swap.right _ (Swap.root _ _)).collessIndex_eq

-- Three reference values from Figure 2: the seven-leaf caterpillar, the seven-leaf maximally
-- balanced tree, and the fully symmetric tree of height three.
private abbrev one : PlaneTree Unit := leaf ()
private abbrev two := node one one
private abbrev four := node two two

example : (node one (node one (node one (node one (node one two))))).collessIndex = 15 := by decide
example : (node four (node two one)).collessIndex = 2 := by decide
example : (node four four).collessIndex = 0 := by decide

end MathlibExtTest.CollessIndex
