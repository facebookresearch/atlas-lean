/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruences

/-!
# Comparison of regular tripartition counts

The antidiagonal convolution defining `regularTripartitionCount` agrees with the recursive count
of triples `tripleRegularPartitionCount`. This transfers results about the general tuple counts
to the tripartition congruences.
-/

namespace MetaMathlibExt

/-- **Equality of the two regular tripartition counts.** For all natural numbers $\ell$ and $n$,
the antidiagonal count of $\ell$-regular tripartitions of $n$ equals the count obtained by
specializing the recursive tuple count to triples. -/
public theorem regularTripartitionCount_eq_tripleRegularPartitionCount (ℓ n : ℕ) :
    regularTripartitionCount ℓ n = tripleRegularPartitionCount ℓ n := by
  have hsingle (m : ℕ) : kTupleRegularPartitionCount ℓ 1 m = lRegularPartitionCount ℓ m := by
    rw [kTupleRegularPartitionCount_succ]
    simp only [kTupleRegularPartitionCount_zero, Nat.sub_eq_zero_iff_le, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi him
      have hnot : ¬ m ≤ i := by have := Finset.mem_range.mp hi; omega
      simp [hnot]
    · simp
  simp only [regularTripartitionCount, tripleRegularPartitionCount,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, kTupleRegularPartitionCount_succ ℓ 2,
    kTupleRegularPartitionCount_succ ℓ 1, hsingle, Nat.Partition.restricted,
    lRegularPartitionCount, Finset.mul_sum, mul_assoc]

end MetaMathlibExt
