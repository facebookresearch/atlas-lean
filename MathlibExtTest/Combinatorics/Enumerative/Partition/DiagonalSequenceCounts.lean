/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences

namespace MetaMathlibExt

-- The empty partition gives the only diagonal sequence for zero.
example : (Set.range fun p : Nat.Partition 0 => diagonalSequence p.parts).ncard = 1 := by
  rw [Set.range_unique, Set.ncard_singleton]

-- The empty multiset of parts is both distinct and all odd.
example : (Nat.Partition.distincts 0).card = 1 ∧ (Nat.Partition.odds 0).card = 1 := by
  decide

private def rowThree : Nat.Partition 3 := Nat.Partition.ofMultiset {3}
private def twoOne : Nat.Partition 3 := Nat.Partition.ofMultiset {2, 1}
private def colThree : Nat.Partition 3 := Nat.Partition.ofMultiset {1, 1, 1}

-- Enumerate the partitions of three by their largest part.
private theorem univ_partition_three :
    (Finset.univ : Finset (Nat.Partition 3)) = {rowThree, twoOne, colThree} := by
  refine le_antisymm (fun p _ => ?_) (Finset.subset_univ _)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h₃ : 3 ∈ p.parts
  · obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem h₃
    have hs : m.sum = 0 := by simpa [hm, Multiset.sum_cons] using p.parts_sum
    have hzero : m = 0 := Multiset.eq_zero_of_forall_notMem fun x hx =>
      (p.parts_pos (hm ▸ Multiset.mem_cons_of_mem hx)).ne' (Multiset.sum_eq_zero_iff.mp hs x hx)
    exact Or.inl (Nat.Partition.ext (by rw [hm, hzero]; rfl))
  by_cases h₂ : 2 ∈ p.parts
  · obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem h₂
    have hs := p.parts_sum
    rw [hm, Multiset.sum_cons] at hs
    let rest : Nat.Partition 1 := ⟨m, fun hx => p.parts_pos (hm ▸ Multiset.mem_cons_of_mem hx),
      by omega⟩
    have hrest : m = {1} := Nat.Partition.partition_one_parts rest
    exact Or.inr (Or.inl (Nat.Partition.ext (by rw [hm, hrest]; rfl)))
  have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
    Multiset.eq_replicate_card.mpr fun x hx => by
      have hpos := p.parts_pos hx
      have hle := Nat.Partition.le_of_mem_parts hx
      have hne₂ : x ≠ 2 := fun h => h₂ (h ▸ hx)
      have hne₃ : x ≠ 3 := fun h => h₃ (h ▸ hx)
      omega
  have hc : p.parts.card = 3 := by
    simpa [Multiset.sum_replicate, p.parts_sum] using (congrArg Multiset.sum hrep).symm
  exact Or.inr (Or.inr (Nat.Partition.ext (by rw [hrep, hc]; rfl)))

-- At three the distinct-parts partitions are (3) and (2,1), while the odd-parts
-- partitions are (3) and (1,1,1).
private theorem partition_counts_three :
    (Nat.Partition.distincts 3).card = 2 ∧ (Nat.Partition.odds 3).card = 2 := by
  simp only [Nat.Partition.distincts, Nat.Partition.odds, Nat.Partition.restricted,
    univ_partition_three]
  decide +kernel

-- The paper's two extremal partitions of 21 share a diagonal sequence, but only
-- the first has distinct parts. This checks that taking diagonal sequences can
-- identify different partitions while retaining a distinct-parts representative.
example :
    diagonalSequence (↑([8, 6, 4, 3] : List ℕ) : Multiset ℕ) =
        diagonalSequence (↑([4, 4, 4, 3, 2, 2, 1, 1] : List ℕ) : Multiset ℕ) ∧
      (↑([8, 6, 4, 3] : List ℕ) : Multiset ℕ).Nodup ∧
      ¬ (↑([4, 4, 4, 3, 2, 2, 1, 1] : List ℕ) : Multiset ℕ).Nodup := by
  refine ⟨?_, by decide⟩
  simpa only [diagonalMaxPartition_four_example, diagonalMinPartition_four_example] using
    (diagonalSequence_max_eq_min_and_multiset 4 (fun k => [0, 1, 1, 0, 2].getD k 0)).1

-- Client of the count: all three quantities are equal to two at three.
example : (Set.range fun p : Nat.Partition 3 => diagonalSequence p.parts).ncard = 2 ∧
    (Nat.Partition.odds 3).card = 2 := by
  obtain ⟨hd, ho⟩ := ncard_diagonalSequences_eq_card_distincts 3
  exact ⟨hd.trans partition_counts_three.1, ho.symm.trans partition_counts_three.1⟩

end MetaMathlibExt
