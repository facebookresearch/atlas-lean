/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JosephusJosephusAddEqOfLe

open MetaMathlibExt MathlibExt.NumberTheory.JosephusWanted

private theorem josephus_three_three : josephus 3 3 = 2 := by
  rw [josephus_succ 3 2 (by decide) (by decide),
    josephus_succ 3 1 (by decide) (by decide), josephus_one 3 (by decide)]

-- Compute both sides at the first wrap, without using the new theorem.
example : josephus 3 (3 + 1) = josephus 3 3 + 3 * 1 - (3 + 1) := by
  calc
    josephus 3 (3 + 1) = 1 := by
      rw [josephus_succ 3 3 (by decide) (by decide), josephus_three_three]
    _ = josephus 3 3 + 3 * 1 - (3 + 1) := by rw [josephus_three_three]

-- With more than one wrap, subtracting the circle size once gives the wrong answer.
example : josephus 4 (1 + 1) ≠ josephus 4 1 + 4 * 1 - (1 + 1) := by
  rw [josephus_succ 4 1 (by decide) (by decide), josephus_one 4 (by decide)]
  decide

example : josephus 3 (3 + 1) = josephus 3 3 + 3 * 1 - (3 + 1) := by
  refine josephus_add_eq_sub_of_minimal 3 3 1 (by decide) (by decide) ⟨?_, ?_⟩ ?_
  · intro m hm
    have : m = 0 := by omega
    subst m
    rw [josephus_three_three]
    decide
  · rw [josephus_three_three]
    decide
  · rw [josephus_three_three]
    decide
