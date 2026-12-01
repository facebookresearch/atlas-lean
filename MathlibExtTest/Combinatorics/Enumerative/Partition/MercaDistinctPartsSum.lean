/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSum

open MetaMathlibExt

-- No part in this residue class fits in a partition of n.
example (m r n : ℕ) (hrm : r < m) (hnr : n < r) : sumDistinctPartsModEq m r n = 0 := by
  rw [sumDistinctPartsModEq_eq_sum_partition m r n hrm]
  apply Finset.sum_eq_zero
  intro j hj
  have := (Finset.mem_filter.mp hj).2
  omega

-- The partition 1 + 1 contributes its repeated part only once.
example : sumDistinctPartsModEq 2 1 2 = 1 := by
  rw [sumDistinctPartsModEq_eq_sum_partition 2 1 2 (by decide)]
  simp [Finset.sum_filter, Finset.sum_range_succ]

-- The full residue class includes the endpoint 2 and a zero-weight term at 0.
example : sumDistinctPartsModEq 1 0 2 = 3 := by
  rw [sumDistinctPartsModEq_eq_sum_partition 1 0 2 (by decide)]
  simp [Finset.sum_filter, Finset.sum_range_succ]

example (m : ℕ) : sumDistinctPartsMultAtLeast m 0 = 0 := by
  simp [sumDistinctPartsMultAtLeast]

-- The partitions (2) and (1,1) contribute 2 and 1 respectively.
example : sumDistinctPartsMultAtLeast 1 2 = 3 := by
  rw [sumDistinctPartsMultAtLeast_eq_sum_partition 1 2 (by decide)]
  simp [Finset.sum_filter, Finset.sum_range_succ]

-- Only (1,1,1) meets this threshold, and its part 1 contributes once.
example : sumDistinctPartsMultAtLeast 2 3 = 1 := by
  rw [sumDistinctPartsMultAtLeast_eq_sum_partition 2 3 (by decide)]
  simp [Finset.sum_filter, Finset.sum_range_succ]

example {m n : ℕ} (h : n < m) : sumDistinctPartsMultAtLeast m n = 0 := by
  rw [sumDistinctPartsMultAtLeast_eq_sum_partition m n (by omega)]
  apply Finset.sum_eq_zero
  intro j hj
  obtain rfl | hjpos := Nat.eq_zero_or_pos j
  · simp
  · have hmj := Nat.le_mul_of_pos_right m hjpos
    exact (h.not_ge (hmj.trans (Finset.mem_filter.mp hj).2)).elim

namespace MercaGardenOfEdenTests

-- This enumeration depends only on positive, descending lists, not on the production proof.
private def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | fuel + 1, n + 1, bound =>
    (List.range (min (n + 1) bound)).flatMap fun i =>
      (parts fuel (n + 1 - (i + 1)) (i + 1)).map fun rest => (i + 1) :: rest

private def rankAtMost (bound : ℤ) (n : ℕ) : ℕ :=
  ((parts (n + 1) n n).filter fun xs => (xs.headD 0 : ℤ) - (xs.length : ℤ) ≤ bound).length

private def residueSum (m r n : ℕ) : ℕ :=
  ((parts (n + 1) n n).map fun xs => (xs.eraseDups.filter fun x => x % m == r).sum).sum

private def signedResidue (m r n : ℕ) : ℤ :=
  ((List.range n).map fun i =>
    let j := i + 1
    let b := 3 * (j * (j + 1)) / 2
    if b ≤ n then (-1 : ℤ) ^ (j + 1) * (residueSum m r (n - b) : ℤ) else 0).sum

private def weightedRank (m r n : ℕ) (bound : ℤ) : ℕ :=
  ((List.range (n + 1)).map fun j =>
    let x := m * j + r
    if x ≤ n then x * rankAtMost bound (n - x) else 0).sum

example : (List.range 10).map (fun n => rankAtMost (-2) n) = [0, 0, 0, 1, 1, 2, 3, 5, 7, 10] := by
  decide +kernel

-- Two different residue classes at the same size and an actual rank-cutoff witness.
example : signedResidue 2 1 10 = 42 ∧ weightedRank 2 1 10 (-2) = 42 := by decide +kernel
example : signedResidue 3 2 10 = 24 ∧ weightedRank 3 2 10 (-2) = 24 := by decide +kernel
example : signedResidue 1 0 4 = 1 ∧ weightedRank 1 0 4 (-3) = 0 := by decide +kernel
example : signedResidue 1 0 3 = 0 ∧ weightedRank 1 0 3 (-1) = 1 := by decide +kernel

end MercaGardenOfEdenTests

-- A direct client of the public identity, separately from the list enumeration.
example (n : ℕ) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 3 * (j * (j + 1)) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsModEq 1 0 (n - 3 * (j * (j + 1)) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 1 * j + 0 ≤ n),
          ((1 * j + 0 : ℕ) : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - (1 * j + 0)) =>
              dysonRank μ ≤ -2).card : ℤ) :=
  sumDistinctPartsModEq_eq_gardenOfEden 1 0 n (by decide)
