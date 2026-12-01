/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts

/-!
# Counting parts of a fixed size in distinct n-color partitions

For every natural number `j`, we relate the series counting parts of size `j` across distinct
n-color partitions to the series counting the partitions themselves. For each color of size `j`,
inserting that part bijects partitions omitting it with partitions containing it at weight `j`
higher. The resulting coefficient recurrence also handles the absence of parts below weight `j`.
At `j = 0` both sides are zero.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS **25** (2025), Article A94, pp. 1–11, Theorem 11, p. 9.
* The count by marked color parallels `nColor_partsMultiplicityGe_eq_sum` in
  `MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts`, which counts colored parts
  of unrestricted partitions by a multiplicity threshold.
-/

open Finset PowerSeries

namespace MetaMathlibExt

private def distinctPartitions (m : ℕ) : Finset (Multiset (ℕ × ℕ)) :=
  (nColorPartitions m).filter Multiset.Nodup

private def countParts (m j : ℕ) : ℕ :=
  ∑ s ∈ distinctPartitions m, (s.filter fun p => p.1 = j).card

-- Count occurrences by their colors instead of by their partitions.
private theorem countParts_eq_sum_colors (m j : ℕ) :
    countParts m j = ∑ c ∈ Icc 1 j, ((distinctPartitions m).filter fun s => (j, c) ∈ s).card := by
  unfold countParts
  calc
    _ = ∑ s ∈ distinctPartitions m, ((Icc 1 j).filter fun c => (j, c) ∈ s).card := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨hs, hnd⟩ := mem_filter.mp hs
      have hvalid := ((mem_nColorPartitions m s).mp hs).1
      rw [← Multiset.toFinset_card_of_nodup (hnd.filter _)]
      apply card_bij (fun p _ => p.2)
      · rintro ⟨k, c⟩ hp
        obtain ⟨hp, hsize⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
        change k = j at hsize
        subst k
        exact mem_filter.mpr ⟨mem_Icc.mpr (hvalid (j, c) hp), hp⟩
      · intro p hp q hq heq
        have hpj := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)).2
        have hqj := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hq)).2
        exact Prod.ext (hpj.trans hqj.symm) heq
      · intro c hc
        exact ⟨(j, c), Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
          ⟨(mem_filter.mp hc).2, rfl⟩), rfl⟩
    _ = _ := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm

-- Insertion of a marked part preserves distinctness exactly when the part was absent.
private theorem card_with_color {m j c : ℕ} (hc : c ∈ Icc 1 j) :
    ((distinctPartitions (m + j)).filter fun s => (j, c) ∈ s).card =
      ((distinctPartitions m).filter fun s => (j, c) ∉ s).card := by
  let insertPart : Multiset (ℕ × ℕ) ↪ Multiset (ℕ × ℕ) :=
    ⟨Multiset.cons (j, c), fun _ _ => (Multiset.cons_inj_right (j, c)).mp⟩
  have h : (distinctPartitions (m + j)).filter (fun s => (j, c) ∈ s) =
      ((distinctPartitions m).filter fun s => (j, c) ∉ s).map insertPart := by
    ext s
    simp only [mem_filter, distinctPartitions, mem_nColorPartitions, mem_map, insertPart]
    constructor
    · rintro ⟨⟨⟨hvalid, hsum⟩, hnd⟩, hmem⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons] at hvalid hsum hnd
      exact ⟨t, ⟨⟨⟨hvalid.2, by omega⟩, hnd.2⟩, hnd.1⟩, rfl⟩
    · rintro ⟨t, ⟨⟨⟨hvalid, hsum⟩, hnd⟩, habsent⟩, he⟩
      change (j, c) ::ₘ t = s at he
      subst s
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons, Multiset.mem_cons_self, and_true, hsum, add_comm j m]
      exact ⟨⟨mem_Icc.mp hc, hvalid⟩, habsent, hnd⟩
  rw [h, card_map]

private theorem countParts_add (m j : ℕ) :
    countParts (m + j) j + countParts m j = j * (distinctPartitions m).card := by
  rw [countParts_eq_sum_colors, countParts_eq_sum_colors, ← sum_add_distrib]
  calc
    _ = ∑ _c ∈ Icc 1 j, (distinctPartitions m).card := by
      refine sum_congr rfl fun c hc => ?_
      rw [card_with_color hc, add_comm]
      exact card_filter_add_card_filter_not (s := distinctPartitions m) (fun s => (j, c) ∈ s)
    _ = _ := by simp [Nat.card_Icc]

private theorem countParts_eq_zero_of_lt {m j : ℕ} (h : m < j) : countParts m j = 0 := by
  apply sum_eq_zero
  intro s hs
  apply Multiset.card_eq_zero.mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hsize⟩ := Multiset.mem_filter.mp hp
  have hsum := ((mem_nColorPartitions m s).mp (mem_filter.mp hs).1).2
  have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)
  omega

/-- **Generating function for parts of a given size in distinct $n$-color partitions.** Call an
$n$-color partition distinct when no colored part occurs more than once. For a natural number
$j$, let $Q(D, j, m)$ be the total number of parts of size $j$ (of any color) over the distinct
$n$-color partitions of $m$, and let $C(D, m)$ be the number of distinct $n$-color partitions of
$m$. Then, as formal power series in $q$ over $\mathbb{Q}$,
$$\sum_{m \ge 0} Q(D, j, m) \, q^m = \frac{j q^j}{1 + q^j} \sum_{m \ge 0} C(D, m) \, q^m.$$

The paper assumes $j \ge 1$; for $j = 0$ both sides vanish.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 11 (`integers-2025-A94-thm-11`). -/
public theorem nColor_distinctPartsCountOf_generatingFunction (j : ℕ) :
    (PowerSeries.mk fun n =>
        ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup), (s.filter fun p => p.1 = j).card :
          ℕ) : ℚ)) =
      (j : ℚ⟦X⟧) * X ^ j * (1 + X ^ j)⁻¹ *
        PowerSeries.mk fun n => (((nColorPartitions n).filter fun s => s.Nodup).card : ℚ) := by
  let A : ℚ⟦X⟧ := PowerSeries.mk fun n => (countParts n j : ℚ)
  let D : ℚ⟦X⟧ := PowerSeries.mk fun n => ((distinctPartitions n).card : ℚ)
  change A = (j : ℚ⟦X⟧) * X ^ j * (1 + X ^ j)⁻¹ * D
  by_cases hj : j = 0
  · subst j
    ext n
    simp [A, countParts_eq_sum_colors]
  have h : (1 + X ^ j) * A = X ^ j * ((j : ℚ⟦X⟧) * D) := by
    ext n
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul', coeff_X_pow_mul']
    simp only [A, D, coeff_mk, coeff_natCast_mul]
    split_ifs with hn
    · have hc := countParts_add (n - j) j
      rw [Nat.sub_add_cancel hn] at hc
      exact_mod_cast hc
    · simp [countParts_eq_zero_of_lt (Nat.lt_of_not_ge hn)]
  have hinv : ((1 + X ^ j : ℚ⟦X⟧)⁻¹) * (1 + X ^ j) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [hj])
  calc
    A = (1 + X ^ j)⁻¹ * ((1 + X ^ j) * A) := by rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [h]; ac_rfl

end MetaMathlibExt
