/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsHalvedPerfectIsDoublePerfectNotTypeA

/-!
# Halved perfect partitions: examples

Example 4 of the source, `(1, 2^2, 3^4)` for `N = 17` and `r = 2` from `30 = 2 · 3 · 5`, and the
partition `(1^3, 4^2, 6^3, 24)` for `N = 53` and `r = 5` from `96 = 4 · 3 · 4 · 2`, which has two
factors after the cut and a last factor `2`.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Section 4 (examples after Remark 3), Theorem 5 and Example 4.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsHalvedPerfect

open MetaMathlibExt

-- Example 4 of the source.
example : IsDoublePerfectOfOrder 2 17 {1, 2, 2, 3, 3, 3, 3} ∧
    ¬ IsTypeADoublePerfect 2 17 {1, 2, 2, 3, 3, 3, 3} := by
  have h := halvedPerfect_isDoublePerfect_not_typeA 2 17 (by decide) [2, 3] [5] (by simp)
    (by simp) (by simp) (by simp) (by decide) (by decide) (by simp) (by simp)
  have e : perfectPartitionOfFactorization [2, 3] +
      (perfectPartitionOfFactorization [5]).map ((2 + 1) * ·) = {1, 2, 2, 3, 3, 3, 3} := by
    decide
  rwa [e] at h

-- Two factors after the cut; the last factor may be `2`.
example : IsDoublePerfectOfOrder 5 53 {1, 1, 1, 4, 4, 6, 6, 6, 24} ∧
    ¬ IsTypeADoublePerfect 5 53 {1, 1, 1, 4, 4, 6, 6, 6, 24} := by
  have h := halvedPerfect_isDoublePerfect_not_typeA 5 53 (by decide) [4, 3] [4, 2] (by simp)
    (by simp) (by simp) (by simp) (by decide) (by decide) (by simp) (by simp)
  have e : perfectPartitionOfFactorization [4, 3] +
      (perfectPartitionOfFactorization [4, 2]).map ((5 + 1) * ·) =
        {1, 1, 1, 4, 4, 6, 6, 6, 24} := by
    decide
  rwa [e] at h

end MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsHalvedPerfect
