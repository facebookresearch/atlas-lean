/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions

/-! # Tests for adding equal parts to Type-A double-perfect partitions -/

namespace MetaMathlibExt

-- Enumerate distinct sub-multisets using Mathlib, including the empty subpartition.
private theorem perfect_of_checked_counts (l : Multiset ℕ) (n : ℕ) (hsum : l.sum = n)
    (h : ∀ k ∈ Finset.range (n + 1), (l.powerset.toFinset.filter fun s => s.sum = k).card = 1) :
    IsPerfectPartition n l := by
  apply isPerfectPartition_iff_existsUnique.mpr
  refine ⟨hsum, fun k hk => ?_⟩
  simpa only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] using
    Finset.card_eq_one_iff_existsUnique.mp (h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

-- The singleton construction at the minimum total: the core is (1, 1).
private theorem type_a_four : IsTypeADoublePerfect 1 4 {1, 1, 2} := by
  apply (isTypeADoublePerfect_iff 1 4 (by decide) (by decide) _).mpr
  exact ⟨{1, 1}, perfect_of_checked_counts _ 2 (by decide) (by decide),
    Or.inr ⟨by decide, by decide, by decide⟩⟩

-- Adding one 3 changes the perfect core to (1, 1, 3), still with no part 2.
example : IsTypeADoublePerfect 1 7 ({1, 1, 2} + Multiset.replicate 1 3) := by
  apply (isTypeADoublePerfect_iff 1 7 (by decide) (by decide) _).mpr
  exact ⟨{1, 1, 3}, perfect_of_checked_counts _ 5 (by decide) (by decide),
    Or.inr ⟨by decide, by decide, by decide⟩⟩

-- The two-ones construction starts with the core (1, 2).
example : IsTypeADoublePerfect 1 5 {1, 1, 1, 2} := by
  apply (isTypeADoublePerfect_iff 1 5 (by decide) (by decide) _).mpr
  exact ⟨{1, 2}, perfect_of_checked_counts _ 3 (by decide) (by decide),
    Or.inl ⟨by decide, by decide⟩⟩

-- After adding two 4s, the core (1, 2, 4, 4) still has just one part 1.
example : IsTypeADoublePerfect 1 13 ({1, 1, 1, 2} + Multiset.replicate 2 4) := by
  apply (isTypeADoublePerfect_iff 1 13 (by decide) (by decide) _).mpr
  exact ⟨{1, 2, 4, 4}, perfect_of_checked_counts _ 11 (by decide) (by decide),
    Or.inl ⟨by decide, by decide⟩⟩

-- Enumerate every sum through the total on both sides of the lower-bound example.
private def countVector (l : Multiset ℕ) (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun k => (l.powerset.toFinset.filter fun s => s.sum = k).card

example : countVector {1, 1, 2} 4 = [1, 1, 2, 1, 1] ∧
    countVector ({1, 1, 2} + Multiset.replicate 1 3) 7 = [1, 1, 2, 2, 2, 2, 1, 1] := by
  decide

-- Client: use Proposition 3 from the lower-bound case with one inserted part.
example : IsTypeADoublePerfect 1 7 ({1, 1, 2} + Multiset.replicate 1 3) :=
  isTypeADoublePerfect_add_replicate 1 4 (by decide) (by decide) _ type_a_four 1

end MetaMathlibExt
