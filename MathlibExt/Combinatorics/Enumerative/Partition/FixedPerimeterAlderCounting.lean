/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fixed perimeter partition count decompositions

The total count of $d$-distinct partitions can be summed by length, and the total count of
partitions into the two residue classes can be summed by largest part. Neither decomposition
needs positivity assumptions on the parameters; at perimeter zero both sums are empty.

## References

* Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of Alder-Type
  Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024), Article A102,
  pp. 1–17, Section 3, p. 9 and Section 4.2, pp. 12–13.
-/

open scoped BigOperators

namespace MetaMathlibExt

private theorem arm_leg_pos {n : ℕ} {s : Multiset ℕ} (hs : s ∈ fixedPerimeterPartitions n) :
    0 < s.sup ∧ 0 < s.card := by
  obtain ⟨hpos, hsum⟩ := mem_fixedPerimeterPartitions.mp hs
  have hne : s ≠ 0 := by rintro rfl; simp at hsum
  obtain ⟨x, hx⟩ := Multiset.toFinset_nonempty.mpr hne
  exact ⟨(hpos x (Multiset.mem_toFinset.mp hx)).trans_le
    (Multiset.le_sup (Multiset.mem_toFinset.mp hx)), Multiset.card_pos.mpr hne⟩

-- Either coordinate of an arm/leg pair can index the fibers.
private theorem card_eq_sum_arm_leg {n : ℕ} (P : Multiset ℕ → Prop) [DecidablePred P]
    (t : Finset ℕ) (key : Multiset ℕ → ℕ) (m k : ℕ → ℕ)
    (hkey : ∀ s ∈ fixedPerimeterPartitions n, key s ∈ t)
    (hsum : ∀ i ∈ t, m i + k i - 1 = n)
    (hfiber : ∀ i ∈ t, ∀ s ∈ fixedPerimeterPartitions n,
      key s = i ↔ s.sup = m i ∧ s.card = k i) :
    ((fixedPerimeterPartitions n).filter P).card =
      ∑ i ∈ t, ((fixedPerimeterPartitions (m i + k i - 1)).filter fun s =>
        s.sup = m i ∧ s.card = k i ∧ P s).card := by
  calc
    _ = ∑ i ∈ t, (((fixedPerimeterPartitions n).filter P).filter fun s => key s = i).card :=
      Finset.card_eq_sum_card_fiberwise fun s hs => hkey s (Finset.mem_filter.mp hs).1
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hsum i hi]
      congr 1
      ext s
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hs, hp⟩, h⟩
        obtain ⟨hm, hk⟩ := (hfiber i hi s hs).mp h
        exact ⟨hs, hm, hk, hp⟩
      · rintro ⟨hs, hm, hk, hp⟩
        exact ⟨⟨hs, hp⟩, (hfiber i hi s hs).mpr ⟨hm, hk⟩⟩

/-- **Sum of distinct-part counts by length.** For natural numbers $d$, $a$ and $n$, the
$d$-distinct partitions of perimeter $n$ with parts at least $a$ are counted by summing the
arm/leg counts for largest part $n-j$ and length $j+1$ over $0 \le j < n$. -/
public theorem perimeterDistinctCount_eq_sum_armLegCount (d a n : ℕ) :
    perimeterDistinctCount d a n =
      ∑ j ∈ Finset.range n, perimeterDistinctArmLegCount d a (n - j) (j + 1) := by
  unfold perimeterDistinctCount perimeterDistinctArmLegCount
  refine card_eq_sum_arm_leg _ _ (fun s => s.card - 1) _ _ ?_ ?_ ?_
  · intro s hs
    have := (mem_fixedPerimeterPartitions.mp hs).2
    have := arm_leg_pos hs
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have := Finset.mem_range.mp hj
    omega
  · intro j _ s hs
    have := (mem_fixedPerimeterPartitions.mp hs).2
    have := arm_leg_pos hs
    omega

/-- **Sum of two-residue counts by largest part.** For natural numbers $d$, $a$ and $n$, the
partitions of perimeter $n$ into parts congruent to $a$ or $-a$ modulo $d+3$ are counted by summing
the arm/leg counts for largest part $m$ and length $n+1-m$ over $1 \le m \le n$. -/
public theorem perimeterPMResidueCount_eq_sum_armLegCount (d a n : ℕ) :
    perimeterPMResidueCount d a n =
      ∑ m ∈ Finset.Icc 1 n, perimeterPMResidueArmLegCount d a m (n + 1 - m) := by
  unfold perimeterPMResidueCount perimeterPMResidueArmLegCount
  refine card_eq_sum_arm_leg _ _ Multiset.sup _ _ ?_ ?_ ?_
  · intro s hs
    have := (mem_fixedPerimeterPartitions.mp hs).2
    have := arm_leg_pos hs
    exact Finset.mem_Icc.mpr (by omega)
  · intro m hm
    have := Finset.mem_Icc.mp hm
    omega
  · intro m _ s hs
    have := (mem_fixedPerimeterPartitions.mp hs).2
    omega

end MetaMathlibExt
