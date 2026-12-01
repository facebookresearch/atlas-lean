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
  exact (sumDistinctParts_small_values m 0).2.1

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

-- At m = 2 and n = 5 the only signed term is s₂(2), and only the partition
-- (1, 1, 1) of 3 contributes on the rank side. Compute the sides separately.
example :
    ∑ j ∈ (Finset.Icc 1 5).filter (fun j => 3 * (j * (j + 1)) / 2 ≤ 5),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsMultAtLeast 2 (5 - 3 * (j * (j + 1)) / 2) : ℤ)
      = 1 := by
  have hs : ((Finset.Icc 1 5).filter (fun j => 3 * (j * (j + 1)) / 2 ≤ 5)) = {1} := by
    decide +kernel
  rw [hs, Finset.sum_singleton]
  have h : sumDistinctPartsMultAtLeast 2 2 = 1 := by
    rw [sumDistinctPartsMultAtLeast_eq_sum_partition 2 2 (by decide)]
    simp [Finset.sum_filter, Finset.sum_range_succ]
  simpa using congrArg (fun x : ℕ => (x : ℤ)) h

example :
    ∑ j ∈ (Finset.range (5 + 1)).filter (fun j => 2 * j ≤ 5),
        (j : ℤ) * ((Finset.univ.filter fun μ : Nat.Partition (5 - 2 * j) =>
          dysonRank μ ≤ -2).card : ℤ) = 1 := by
  have hthree : (Finset.univ.filter (fun μ : Nat.Partition 3 => dysonRank μ ≤ -2)).card = 1 := by
    let p := Nat.Partition.ofSums 3 ({1, 1, 1} : Multiset ℕ) (by decide)
    refine Finset.card_eq_one.mpr ⟨p, ?_⟩
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [dysonRank_le_neg_two_iff]
    have hp : p.parts = {1, 1, 1} := by decide +kernel
    constructor
    · intro h
      have card_le_sum (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) : s.card ≤ s.sum := by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
            have ha := hs a (Multiset.mem_cons_self _ _)
            have ht := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
            simp only [Multiset.card_cons, Multiset.sum_cons]
            omega
      have hcard : μ.parts.card ≤ 3 :=
        (card_le_sum _ fun _ => μ.parts_pos).trans_eq μ.parts_sum
      have hparts : μ.parts = Multiset.replicate μ.parts.card 1 :=
        Multiset.eq_replicate_card.mpr fun x hx =>
          (show x ≤ 1 from by have := Multiset.le_sup hx; omega).antisymm (μ.parts_pos hx)
      have hlength : μ.parts.card = 3 := by
        simpa using (congrArg Multiset.sum hparts).symm.trans μ.parts_sum
      exact Nat.Partition.ext (by rw [hparts, hlength, hp]; decide +kernel)
    · rintro rfl
      rw [hp]
      decide +kernel
  have hone : -2 < dysonRank (default : Nat.Partition 1) := by
    rw [(dysonRank_small_values (default : Nat.Partition 0) default).2]
    decide
  have hs : ((Finset.range (5 + 1)).filter (fun j => 2 * j ≤ 5)) = {0, 1, 2} := by
    decide +kernel
  rw [hs]
  simp [Finset.sum_insert, hthree, hone]

example (n : ℕ) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 3 * (j * (j + 1)) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsMultAtLeast 2 (n - 3 * (j * (j + 1)) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 2 * j ≤ n),
          (j : ℤ) * ((Finset.univ.filter fun μ : Nat.Partition (n - 2 * j) =>
            dysonRank μ ≤ -2).card : ℤ) :=
  sumDistinctPartsMultAtLeast_eq_gardenOfEden 2 n (by decide)
