/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The odd-divisor sum for n-color partitions into odd parts

For a positive size $m$, the total number of parts over the $n$-color partitions of $m$ into
odd parts is the same whether or not the partitions are first grouped by the parity of their
number of parts. We count the parts by removing a positive number of copies of a single colored
part. The residual partition still has only odd parts. Grouping by the total size removed gives
the odd-divisor sum, since a part of size $d$ has $d$ colors.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  [INTEGERS 25 (2025), Article A94](https://math.colgate.edu/~integers/z94/z94.pdf),
  pp. 1–11, Corollary 12 (p. 10). The paper uses generating functions; we give a finite
  counting proof.
* The counting proof adapts the multiplicity layers (`card_selectedParts_eq_sum_layers`),
  removal bijection (`card_count_ge`), and divisor reindexing (`sum_by_divisors`) from
  `MathlibExt.Combinatorics.Enumerative.Partition.NColorEvenPartsDivisorSum`.
-/

namespace MetaMathlibExt

open Finset

private def oddPartitions (m : ℕ) : Finset (Multiset (ℕ × ℕ)) :=
  (nColorPartitions m).filter fun s => ∀ p ∈ s, Odd p.1

private def oddColoredParts (m : ℕ) : Finset (ℕ × ℕ) :=
  (nColorPartsUpTo m).toFinset.filter fun p => Odd p.1

private lemma mem_oddColoredParts {m : ℕ} {p : ℕ × ℕ} :
    p ∈ oddColoredParts m ↔ (1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ m) ∧ Odd p.1 := by
  simp only [oddColoredParts, mem_filter, List.mem_toFinset, mem_nColorPartsUpTo]

-- The bijection removes or restores copies of an odd part, so all parts on both sides are odd.
private lemma card_oddPartitions_count_ge {m q : ℕ} {p : ℕ × ℕ}
    (hc : 1 ≤ p.2 ∧ p.2 ≤ p.1) (hp : Odd p.1) (hqm : q * p.1 ≤ m) :
    ((oddPartitions m).filter fun s => q ≤ s.count p).card =
      (oddPartitions (m - q * p.1)).card := by
  refine card_nbij' (fun s => s - Multiset.replicate q p)
    (fun s => s + Multiset.replicate q p) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs, hq⟩ := mem_filter.mp hs
    obtain ⟨hs, hodd⟩ := mem_filter.mp hs
    obtain ⟨hcolors, hsize⟩ := (mem_nColorPartitions m s).mp hs
    have hrep := Multiset.le_count_iff_replicate_le.mp hq
    have hsub {x : ℕ × ℕ} (hx : x ∈ s - Multiset.replicate q p) : x ∈ s :=
      Multiset.mem_of_le (Multiset.sub_le_self ..) hx
    have hsum : ((s - Multiset.replicate q p).map Prod.fst).sum + q * p.1 = m := by
      calc
        _ = (((s - Multiset.replicate q p) + Multiset.replicate q p).map Prod.fst).sum := by
          simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
            Multiset.sum_replicate, smul_eq_mul]
        _ = m := by rw [Multiset.sub_add_cancel hrep, hsize]
    exact mem_filter.mpr ⟨(mem_nColorPartitions _ _).mpr
      ⟨fun x hx => hcolors x (hsub hx), Nat.eq_sub_of_add_eq hsum⟩, fun x hx => hodd x (hsub hx)⟩
  · intro s hs
    obtain ⟨hs, hodd⟩ := mem_filter.mp hs
    obtain ⟨hcolors, hsize⟩ := (mem_nColorPartitions _ _).mp hs
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩, ?_⟩,
      Multiset.le_count_iff_replicate_le.mpr (Multiset.le_add_left _ _)⟩
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hcolors x hx
      · rwa [Multiset.eq_of_mem_replicate hx]
    · simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, smul_eq_mul, hsize, Nat.sub_add_cancel hqm]
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hodd x hx
      · rwa [Multiset.eq_of_mem_replicate hx]
  · intro s hs
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp (mem_filter.mp hs).2)
  · intro s _
    exact Multiset.add_sub_cancel_right

-- A part with multiplicity `c` is counted once in each of the layers `1, …, c`.
private lemma card_oddPartition_eq_sum_layers {m : ℕ} {s : Multiset (ℕ × ℕ)}
    (hs : s ∈ oddPartitions m) :
    s.card = ∑ p ∈ oddColoredParts m, ((Icc 1 (m / p.1)).filter fun q => q ≤ s.count p).card := by
  obtain ⟨hcolors, hsize⟩ := (mem_nColorPartitions m s).mp (mem_filter.mp hs).1
  have hpalette (p : ℕ × ℕ) (hp : p ∈ s) : p ∈ oddColoredParts m :=
    mem_oddColoredParts.mpr ⟨⟨(hcolors p hp).1, (hcolors p hp).2,
      hsize ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)⟩,
      (mem_filter.mp hs).2 p hp⟩
  rw [← Multiset.sum_count_eq_card hpalette]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨⟨hc, hcd, _⟩, _⟩ := mem_oddColoredParts.mp hp
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
    (Multiset.le_count_iff_replicate_le.mp (le_rfl : s.count p ≤ s.count p))
  have hbound : s.count p ≤ m / p.1 := by
    apply (Nat.le_div_iff_mul_le (hc.trans hcd)).mpr
    have hweight := congrArg (fun u : Multiset (ℕ × ℕ) => (u.map Prod.fst).sum) ht
    simp only [hsize, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, smul_eq_mul] at hweight
    exact hweight ▸ Nat.le_add_right _ _
  have hlayers : (Icc 1 (m / p.1)).filter (fun q => q ≤ s.count p) = Icc 1 (s.count p) := by
    ext q
    simp only [mem_filter, mem_Icc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hbound⟩, h.2⟩⟩
  rw [hlayers, Nat.card_Icc, Nat.add_sub_cancel]

-- Reindex a part `(d, j)` and a copy count `q` by `(q * d, d, j)`.
private lemma sum_by_odd_divisors (m : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ oddColoredParts m, ∑ q ∈ Icc 1 (m / p.1), f (q * p.1) =
      ∑ k ∈ Icc 1 m, sigmaOdd k * f k := by
  calc
    _ = ∑ a ∈ (oddColoredParts m).sigma (fun p => Icc 1 (m / p.1)),
          f (a.2 * a.1.1) := (sum_sigma ..).symm
    _ = ∑ b ∈ (Icc 1 m).sigma (fun k => (k.divisors.filter Odd).sigma (Icc 1)), f b.1 := by
      refine sum_nbij' (fun a => ⟨a.2 * a.1.1, a.1.1, a.1.2⟩)
        (fun b => ⟨(b.2.1, b.2.2), b.1 / b.2.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨p, q⟩ ha
        obtain ⟨hp, hq⟩ := mem_sigma.mp ha
        obtain ⟨⟨hc, hcd, _⟩, hodd⟩ := mem_oddColoredParts.mp hp
        obtain ⟨hq_pos, hq_le⟩ := mem_Icc.mp hq
        have hd := hc.trans hcd
        have hk := Nat.mul_pos hq_pos hd
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hk, (Nat.le_div_iff_mul_le hd).mp hq_le⟩,
          mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hk.ne'⟩, hodd⟩,
            mem_Icc.mpr ⟨hc, hcd⟩⟩⟩
      · rintro ⟨k, d, j⟩ hb
        obtain ⟨hk, hj⟩ := mem_sigma.mp hb
        obtain ⟨hd, hj⟩ := mem_sigma.mp hj
        obtain ⟨hdiv, hodd⟩ := mem_filter.mp hd
        have hd_pos := Nat.pos_of_mem_divisors hdiv
        have hdk := Nat.divisor_le hdiv
        exact mem_sigma.mpr ⟨mem_oddColoredParts.mpr
          ⟨⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2, hdk.trans (mem_Icc.mp hk).2⟩, hodd⟩,
          mem_Icc.mpr ⟨Nat.div_pos hdk hd_pos, Nat.div_le_div_right (mem_Icc.mp hk).2⟩⟩
      · rintro ⟨p, q⟩ ha
        obtain ⟨⟨hc, hcd, _⟩, _⟩ := mem_oddColoredParts.mp (mem_sigma.mp ha).1
        simp [Nat.mul_div_cancel _ (hc.trans hcd)]
      · rintro ⟨k, d, j⟩ hb
        have hdiv := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hb).2).1).1
        simp [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdiv)]
    _ = _ := by
      simp_rw [sum_sigma, sum_const, Nat.card_Icc, Nat.add_sub_cancel, Nat.nsmul_eq_mul,
        sigmaOdd, sum_mul]

/-- **Odd-divisor sums from bounded sizes.** If `0 < t ≤ m`, summing each odd size `j` from
`1` to `m` that divides `t`, with weight `j`, gives `sigmaOdd t`. -/
public theorem sum_odd_sizes_dvd_eq_sigmaOdd {m t : ℕ} (ht : 0 < t) (htm : t ≤ m) :
    ∑ j ∈ (Icc 1 m).filter Odd, (if j ∣ t then j else 0) = sigmaOdd t := by
  have h := sum_by_odd_divisors m (fun k => if k = t then 1 else 0)
  have htmem : t ∈ Icc 1 m := mem_Icc.mpr ⟨ht, htm⟩
  have hr : (∑ k ∈ Icc 1 m, sigmaOdd k * (if k = t then 1 else 0)) = sigmaOdd t := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', htmem, ite_true]
  rw [hr] at h
  rw [← h]
  calc
    _ = ∑ j ∈ (Icc 1 m).filter Odd, ∑ _ ∈ Icc 1 j, if j ∣ t then 1 else 0 := by
      refine sum_congr rfl fun j _ => ?_
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, Nat.nsmul_eq_mul, mul_ite,
        mul_one, mul_zero]
    _ = ∑ p ∈ oddColoredParts m, if p.1 ∣ t then 1 else 0 := by
      symm
      refine sum_finset_product _ _ _ (fun p => ?_)
      simp only [mem_oddColoredParts, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hc, hcd, hdm⟩, ho⟩
        exact ⟨⟨⟨hc.trans hcd, hdm⟩, ho⟩, hc, hcd⟩
      · rintro ⟨⟨⟨_, hdm⟩, ho⟩, hc, hcd⟩
        exact ⟨⟨hc, hcd, hdm⟩, ho⟩
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨⟨hc, hcd, _⟩, _⟩ := mem_oddColoredParts.mp hp
      have hpos : 0 < p.1 := hc.trans hcd
      by_cases hd : p.1 ∣ t
      · have hq : t / p.1 ∈ Icc 1 (m / p.1) :=
          mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ht hd) hpos, Nat.div_le_div_right htm⟩
        have he (q : ℕ) : q * p.1 = t ↔ q = t / p.1 := by
          constructor
          · rintro rfl
            rw [Nat.mul_div_cancel _ hpos]
          · rintro rfl
            exact Nat.div_mul_cancel hd
        simp only [he, sum_ite_eq', hd, hq, ite_true]
      · rw [ite_eq_right hd]
        refine (sum_eq_zero fun q _ => ite_eq_right (fun he => hd ⟨q, ?_⟩)).symm
        simpa [mul_comm] using he.symm

/-- **Odd divisor sums count the parts of $n$-color partitions into odd parts.** Say that an
$n$-color partition has odd parts when every part has odd size. For $m \ge 1$, let $U_o(m)$
(resp. $U_e(m)$) be the total number of parts over the $n$-color partitions of $m$ with odd parts
and an odd (resp. even) number of parts, and for $r \ge 0$ let $C(O, r)$ be the number of
$n$-color partitions of $r$ with odd parts. Then
$$U_o(m) + U_e(m) = \sum_{k=1}^{m} \sigma_{\mathrm{odd}}(k) \, C(O, m - k),$$
where $\sigma_{\mathrm{odd}}(k)$ is the sum of the odd divisors of $k$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 12 (`integers-2025-A94-cor-12`). -/
public theorem nColor_oddPartitionParts_byParity_eq_sum_sigmaOdd (m : ℕ) (hm : 1 ≤ m) :
    (∑ s ∈ (nColorPartitions m).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card), s.card) +
        ∑ s ∈ (nColorPartitions m).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card =
      ∑ k ∈ Finset.Icc 1 m,
        sigmaOdd k * ((nColorPartitions (m - k)).filter fun s => ∀ p ∈ s, Odd p.1).card := by
  by_cases hm₀ : m = 0
  · exact (Nat.ne_of_gt hm hm₀).elim
  calc
    _ = ∑ s ∈ oddPartitions m, s.card := by
      simpa only [oddPartitions, filter_filter, Nat.not_even_iff_odd] using
        sum_filter_add_sum_filter_not (oddPartitions m) (fun s => Even s.card) Multiset.card
    _ = ∑ s ∈ oddPartitions m, ∑ p ∈ oddColoredParts m,
          ∑ q ∈ Icc 1 (m / p.1), if q ≤ s.count p then 1 else 0 := by
      refine sum_congr rfl fun s hs => ?_
      simp only [card_oddPartition_eq_sum_layers hs, card_eq_sum_ones, sum_filter]
    _ = ∑ p ∈ oddColoredParts m, ∑ q ∈ Icc 1 (m / p.1),
          ((oddPartitions m).filter fun s => q ≤ s.count p).card := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = ∑ p ∈ oddColoredParts m, ∑ q ∈ Icc 1 (m / p.1),
          (oddPartitions (m - q * p.1)).card := by
      refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
      obtain ⟨⟨hc, hcd, _⟩, hodd⟩ := mem_oddColoredParts.mp hp
      exact card_oddPartitions_count_ge ⟨hc, hcd⟩ hodd
        ((Nat.le_div_iff_mul_le (hc.trans hcd)).mp (mem_Icc.mp hq).2)
    _ = _ := sum_by_odd_divisors m fun k => (oddPartitions (m - k)).card

end MetaMathlibExt
