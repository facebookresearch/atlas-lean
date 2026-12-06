/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookDistinctGenFun

/-!
# Tests for fixed column hooks of prescribed size in distinct partitions

Concrete distinct partitions with positive, zero, and negative shifts give positive
coefficients in the generating function. All examples use column two and hook size at
least two, and include a part shorter than the column index.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 13 (`integers-2025-A28-thm-13`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookDistinctGenFun

open Finset PowerSeries MathlibExt MetaMathlibExt

private noncomputable def series (m k : ℕ) (h : ℤ) : ℚ⟦X⟧ :=
  ∑ l ∈ Icc ((k + 2) / 2) k,
    X ^ ((k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) +
        (((k : ℤ) - h).toNat.choose 2 : ℕ) + ((k - l).choose 2 : ℕ)).toNat *
      (∏ i ∈ range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
      (qPochFin (X : ℚ⟦X⟧) ((k : ℤ) - h - 1).toNat)⁻¹ * gaussBinom X (l - 1) (k - l)

private theorem positive_of_partition (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hh : h < k) (p : n.Partition) (hp : p.parts.Nodup)
    (hr : ((Icc 1 n).filter (fun r => IsFixedColumnHook p m r h ∧
      partitionHookLength p r m = k)).Nonempty) : 0 < coeff n (series m k h) := by
  rw [series, ← fixedColumnHook_hook_distinct_genFun n m k h hm hk hh]
  have hmem : p ∈ (Nat.Partition.distincts n).filter (fun p =>
      ((Icc 1 n).filter (fun r => IsFixedColumnHook p m r h ∧
        partitionHookLength p r m = k)).Nonempty) :=
    mem_filter.mpr ⟨by simpa only [Nat.Partition.distincts, mem_filter, mem_univ,
      true_and] using hp, hr⟩
  exact_mod_cast card_pos.mpr ⟨p, hmem⟩

private def positiveShift : Nat.Partition 12 := ⟨{5, 4, 2, 1}, by decide, by decide⟩

example : (Icc 1 12).filter (fun r => IsFixedColumnHook positiveShift 2 r 2 ∧
    partitionHookLength positiveShift r 2 = 4) = {2} := by decide

example : 0 < coeff 12 (series 2 4 2) := by
  apply positive_of_partition 12 2 4 2 (by decide) (by decide) (by decide) positiveShift
  · decide
  · exact ⟨2, by decide⟩

private def zeroShift : Nat.Partition 8 := ⟨{4, 3, 1}, by decide, by decide⟩

example : (Icc 1 8).filter (fun r => IsFixedColumnHook zeroShift 2 r 0 ∧
    partitionHookLength zeroShift r 2 = 2) = {2} := by decide

example : 0 < coeff 8 (series 2 2 0) := by
  apply positive_of_partition 8 2 2 0 (by decide) (by decide) (by decide) zeroShift
  · decide
  · exact ⟨2, by decide⟩

private def negativeShift : Nat.Partition 13 := ⟨{5, 4, 3, 1}, by decide, by decide⟩

example : (Icc 1 13).filter (fun r => IsFixedColumnHook negativeShift 2 r (-1) ∧
    partitionHookLength negativeShift r 2 = 2) = {3} := by decide

example : 0 < coeff 13 (series 2 2 (-1)) := by
  apply positive_of_partition 13 2 2 (-1) (by decide) (by decide) (by decide) negativeShift
  · decide
  · exact ⟨3, by decide⟩

end MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookDistinctGenFun
