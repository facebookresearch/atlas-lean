/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectNcard

/-!
# Tests for Lee's count of double-perfect partitions

Lee's count gives $d(5) = f(4) - f(1) = 1$, $d(7) = f(6) = 3$, $d(9) = f(8) - f(2) = 3$ and
$d(13) = f(12) - f(3) = 7$, and it fails for $n = 3$ and $n = 1$. The factorizations
$2 \cdot 2 \cdot 3$ and $4 \cdot 3$ of $12$ give the same double-perfect partition of $13$.
MacMahon's partition of $2 \cdot 3$ is a perfect partition of $5$, and $12$ has $8$ ordered
factorizations into factors greater than $1$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 1 (Lee), display (4), and its proof.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectNcard

open MetaMathlibExt

-- `d(5) = f(4) - f(1) = 2 - 1 = 1`: the only double-perfect partition of `5` of order `1` is
-- `(1^3, 2)`, which both factorizations `2 · 2` and `4` of `4` produce.
example : ({l | IsDoublePerfectOfOrder 1 5 l}.ncard : ℤ) = 1 := by
  rw [doublePerfect_ncard 5 (by decide)]
  decide

-- `d(7) = f(6) = 3`.
example : ({l | IsDoublePerfectOfOrder 1 7 l}.ncard : ℤ) = 3 := by
  rw [doublePerfect_ncard 7 (by decide)]
  decide

-- `d(9) = f(8) - f(2) = 4 - 1 = 3`.
example : ({l | IsDoublePerfectOfOrder 1 9 l}.ncard : ℤ) = 3 := by
  rw [doublePerfect_ncard 9 (by decide)]
  decide

-- `d(13) = f(12) - f(3) = 8 - 1 = 7`.
example : ({l | IsDoublePerfectOfOrder 1 13 l}.ncard : ℤ) = 7 := by
  rw [doublePerfect_ncard 13 (by decide)]
  decide

-- The factorizations `2 · 2 · 3` and `4 · 3` of `12` give the same double-perfect partition
-- `(1^3, 2, 4^2)` of `13`: the first begins with `2`, so two parts `1` are added; the second does
-- not, so a part `2` is added.
example : perfectPartitionOfFactorization [2, 2, 3] + {1, 1} =
    perfectPartitionOfFactorization [4, 3] + {2} := by
  decide

-- The count fails for `n = 3`: there are two double-perfect partitions of `3` of order `1`, but
-- `f(2) = 1`.
example : ({l | IsDoublePerfectOfOrder 1 3 l}.ncard : ℤ) ≠
    if 3 % 4 = 1 then
      (orderedFactorizationCount (3 - 1) : ℤ) - orderedFactorizationCount ((3 - 1) / 4)
    else orderedFactorizationCount (3 - 1) := by
  obtain ⟨h3, hf2, -, -⟩ := doublePerfect_ncard_three_one
  rw [h3, Set.ncard_pair (by decide)]
  decide

-- The count fails for `n = 1`: there is one double-perfect partition of `1` of order `1`, but
-- `f(0) - f(0) = 0`.
example : ({l | IsDoublePerfectOfOrder 1 1 l}.ncard : ℤ) ≠
    if 1 % 4 = 1 then
      (orderedFactorizationCount (1 - 1) : ℤ) - orderedFactorizationCount ((1 - 1) / 4)
    else orderedFactorizationCount (1 - 1) := by
  obtain ⟨-, -, h1, -⟩ := doublePerfect_ncard_three_one
  rw [h1, Set.ncard_singleton]
  decide

-- MacMahon's partition `(1, 2^2)` of the factorization `2 · 3` is a perfect partition of `5`.
example : IsPerfectPartition 5 {1, 2, 2} := by
  have h := isPerfectPartition_perfectPartitionOfFactorization [2, 3] (by decide)
  rw [perfectPartitionOfFactorization_two_three] at h
  simpa using h

-- The factorizations `2 · 3` and `3 · 2` of `6` give different perfect partitions of `5`.
example : perfectPartitionOfFactorization [2, 3] ≠ perfectPartitionOfFactorization [3, 2] :=
  fun h => by
    have := perfectPartitionOfFactorization_inj (by decide) (by decide) h
    simp at this

-- `12` has `8` ordered factorizations into factors greater than `1`.
example : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = 12}.ncard = 8 := by
  rw [(finite_and_ncard_factorizations 12).2]
  exact orderedFactorizationCount_small.2.2.2

end MathlibExtTest.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectNcard
