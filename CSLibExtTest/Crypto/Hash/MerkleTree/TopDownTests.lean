/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Hash.MerkleTree.TopDown

/-!
# Tests for the top-down Merkle tree equations
-/

namespace Cslib.Crypto.MerkleTree

private def hashPair (a b : Nat) : Nat := 10 * a + b

-- At a power of two greater than one, the split is strictly below the leaf count.
example : splitPoint 4 = 2 := by decide
example : splitPoint 5 = 4 := by decide
example : splitPoint 0 = 1 := by decide
example : splitPoint 1 = 1 := by decide
example : splitPoint 2 < 2 := splitPoint_lt 2 (by decide)
example : 8 ≤ 2 * splitPoint 8 := le_two_mul_splitPoint 8 (by decide)
example : 0 < splitPoint 0 := splitPoint_pos 0

example : root hashPair ([1, 2, 3, 4, 5] : List Nat) = some 1545 := by
  obtain ⟨a, b, ha, hb, hr⟩ := root_split hashPair [1, 2, 3, 4, 5] (by decide)
  change some 154 = some a at ha
  change some 5 = some b at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb] at hr
  exact hr

example : authPath hashPair [1, 2, 3, 4, 5] 3 = [3, 12, 5] := by
  rw [authPath_split_left hashPair [1, 2, 3, 4, 5] 3 (by decide) (by decide)]
  decide

-- Leaf 4 starts the right subtree, which is a singleton.
example : authPath hashPair [1, 2, 3, 4, 5] 4 = [154] := by
  rw [authPath_split_right hashPair [1, 2, 3, 4, 5] 4 (by decide) (by decide) (by decide)]
  decide

-- The right subtree has its own nonempty path when it contains multiple leaves.
example : authPath hashPair [1, 2, 3, 4, 5, 6, 7] 5 = [5, 7, 154] := by
  rw [authPath_split_right hashPair [1, 2, 3, 4, 5, 6, 7] 5 (by decide) (by decide) (by decide)]
  decide

-- A singleton tree has no right subtree root.
example : root hashPair ([1].drop (splitPoint 1)) = none := by decide

-- The left branch equation fails at the first index of the right subtree.
example : ¬ authPath hashPair [1, 2, 3, 4, 5] 4 =
    authPath hashPair ([1, 2, 3, 4, 5].take (splitPoint 5)) 4 ++
      (root hashPair ([1, 2, 3, 4, 5].drop (splitPoint 5))).toList := by decide

-- The right branch equation fails when the index is the leaf count.
example : ¬ authPath hashPair [1, 2, 3, 4, 5] 5 =
    authPath hashPair ([1, 2, 3, 4, 5].drop (splitPoint 5)) (5 - splitPoint 5) ++
      (root hashPair ([1, 2, 3, 4, 5].take (splitPoint 5))).toList := by decide

-- The split equation also applies to leaf types above Type 0.
example {A : Type 1} (h : A → A → A) (a b : A) :
    root h [a, b] = some (h a b) := by
  obtain ⟨x, y, hx, hy, hr⟩ := root_split h [a, b] (by simp)
  change some a = some x at hx
  change some b = some y at hy
  rw [← Option.some.inj hx, ← Option.some.inj hy] at hr
  exact hr

end Cslib.Crypto.MerkleTree
