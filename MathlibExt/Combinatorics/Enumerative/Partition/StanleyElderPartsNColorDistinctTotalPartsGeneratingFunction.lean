/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset


/-!
# Parts of distinct n-color partitions

We prove the two generating-function identities for the total number of parts in distinct
n-color partitions. A finite-subset expansion with a weight for the number of parts gives
both the unsigned series and the series signed by the parity of the number of parts.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Theorem 8 (`integers-2025-A94-thm-8`).
-/

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt


private theorem marked_subsets {α : Type*} (s : Finset α)
    (f g : α → ℚ⟦X⟧) (hg : ∀ i ∈ s, g i * (1 + f i) = 1) :
    (∑ t ∈ s.powerset, (t.card : ℚ⟦X⟧) * ∏ i ∈ t, f i) =
      (∏ i ∈ s, (1 + f i)) * ∑ i ∈ s, f i * g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hgs : ∀ j ∈ s, g j * (1 + f j) = 1 := fun j hj => hg j (mem_insert_of_mem hj)
    rw [sum_powerset_insert hi, prod_insert hi, sum_insert hi]
    have hterm : (∑ t ∈ s.powerset, ((insert i t).card : ℚ⟦X⟧) * ∏ j ∈ insert i t, f j) =
        f i * ((∑ t ∈ s.powerset, (t.card : ℚ⟦X⟧) * ∏ j ∈ t, f j) +
          ∏ j ∈ s, (1 + f j)) := by
      rw [prod_one_add, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have hit := notMem_mono (mem_powerset.mp ht) hi
      rw [card_insert_of_notMem hit, prod_insert hit, Nat.cast_add, Nat.cast_one]
      ring
    rw [hterm, ih hgs]
    have hgi := hg i (mem_insert_self i s)
    linear_combination -(∏ j ∈ s, (1 + f j)) * f i * hgi

private theorem subset_product (a : ℚ) (t : Finset (ℕ × ℕ)) :
    (∏ p ∈ t, C a * X ^ p.1 : ℚ⟦X⟧) =
      C (a ^ t.card) * X ^ (∑ p ∈ t, p.1) := by
  rw [prod_mul_distrib, prod_const, ← map_pow, prod_pow_eq_pow_sum]

private theorem subset_coeff (a : ℚ) (t : Finset (ℕ × ℕ)) (n : ℕ) :
    coeff n ((t.card : ℚ⟦X⟧) * ∏ p ∈ t, C a * X ^ p.1) =
      if (∑ p ∈ t, p.1) = n then (t.card : ℚ) * a ^ t.card else 0 := by
  rw [subset_product, coeff_natCast_mul, coeff_C_mul_X_pow]
  split_ifs <;> simp_all

private theorem weighted_coeff_stable (a : ℚ) (N n : ℕ) (hn : n ≤ N) :
    coeff n (∑ t ∈ (nColorPartsUpTo N).toFinset.powerset,
      (t.card : ℚ⟦X⟧) * ∏ p ∈ t, C a * X ^ p.1) =
        ∑ s ∈ (nColorPartitions n).filter Multiset.Nodup, (s.card : ℚ) * a ^ s.card := by
  simp only [map_sum, subset_coeff]
  rw [← sum_filter]
  apply sum_bij (fun t _ => t.val)
  · intro t ht
    obtain ⟨ht, hsum⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨(mem_nColorPartitions n _).mpr ⟨?_, ?_⟩, t.nodup⟩
    · intro p hp
      have h := (mem_nColorPartsUpTo N p).mp
        (List.mem_toFinset.mp (mem_powerset.mp ht (by simpa using hp)))
      exact ⟨h.1, h.2.1⟩
    · simpa using hsum
  · intro t ht u hu h
    exact Finset.val_injective h
  · intro s hs
    obtain ⟨hs, hnd⟩ := mem_filter.mp hs
    obtain ⟨hvalid, hsum⟩ := (mem_nColorPartitions n s).mp hs
    refine ⟨s.toFinset, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · intro p hp
      have hps := Multiset.mem_toFinset.mp hp
      exact List.mem_toFinset.mpr ((mem_nColorPartsUpTo N p).mpr
        ⟨(hvalid p hps).1, (hvalid p hps).2,
          (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hps)).trans
            (hsum.le.trans hn)⟩)
    · change (s.toFinset.val.map Prod.fst).sum = n
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
      exact hsum
    · exact (Multiset.toFinset_val s).trans (Multiset.dedup_eq_self.mpr hnd)
  · intro t ht
    rfl

@[to_additive group_colors_sum]
private theorem group_colors {R : Type*} [CommMonoid R] (N : ℕ) (f : ℕ → R) :
    (∏ p ∈ (nColorPartsUpTo N).toFinset, f p.1) =
      ∏ i ∈ range N, f (i + 1) ^ (i + 1) := by
  have h : (∏ i ∈ range N, f (i + 1) ^ (i + 1)) =
      ∏ i ∈ range N, ∏ _j ∈ range (i + 1), f (i + 1) := by simp
  rw [h, ← prod_sigma (range N) (fun i => range (i + 1))
    (fun p : (i : ℕ) × ℕ => f (p.1 + 1))]
  apply prod_bij (fun p _ => ⟨p.1 - 1, p.2 - 1⟩)
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := (mem_nColorPartsUpTo N p).mp (List.mem_toFinset.mp hp)
    simp only [mem_sigma, mem_range]
    omega
  · intro p hp q hq h
    have hp' := (mem_nColorPartsUpTo N p).mp (List.mem_toFinset.mp hp)
    have hq' := (mem_nColorPartsUpTo N q).mp (List.mem_toFinset.mp hq)
    have h1 := congrArg Sigma.fst h
    have h2 := congrArg (fun p : (i : ℕ) × ℕ => p.2) h
    dsimp at h1 h2
    apply Prod.ext <;> omega
  · intro p hp
    obtain ⟨i, j⟩ := p
    simp only [mem_sigma, mem_range] at hp
    refine ⟨(i + 1, j + 1), ?_, ?_⟩
    · exact List.mem_toFinset.mpr ((mem_nColorPartsUpTo N _).mpr (by omega))
    · simp
  · intro p hp
    have hp' := (mem_nColorPartsUpTo N p).mp (List.mem_toFinset.mp hp)
    simp only
    congr 1
    omega

open PowerSeries.WithPiTopology Filter

private theorem finite_weighted_identity (a : ℚ) (N : ℕ) :
    (∑ t ∈ (nColorPartsUpTo N).toFinset.powerset,
      (t.card : ℚ⟦X⟧) * ∏ p ∈ t, C a * X ^ p.1) =
        (∏ i ∈ range N, (1 + C a * X ^ (i + 1)) ^ (i + 1)) *
          ∑ i ∈ range N, (i + 1 : ℚ⟦X⟧) * C a * X ^ (i + 1) *
            (1 + C a * X ^ (i + 1))⁻¹ := by
  have h := marked_subsets (nColorPartsUpTo N).toFinset
    (fun p => C a * X ^ p.1) (fun p => (1 + C a * X ^ p.1)⁻¹) (by
      intro p hp
      have hp' := (mem_nColorPartsUpTo N p).mp (List.mem_toFinset.mp hp)
      have hp0 : p.1 ≠ 0 := by omega
      exact PowerSeries.inv_mul_cancel _ (by simp [hp0]))
  rw [group_colors N (fun k => 1 + C a * X ^ k),
    group_colors_sum N (fun k => C a * X ^ k * (1 + C a * X ^ k)⁻¹)] at h
  simpa only [nsmul_eq_mul, mul_assoc, Nat.cast_add, Nat.cast_one] using h

private theorem summable_weighted (a : ℚ) : Summable (fun i : ℕ =>
    (i + 1 : ℚ⟦X⟧) * C a * X ^ (i + 1) * (1 + C a * X ^ (i + 1))⁻¹) := by
  apply summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  rw [order_mul, order_mul, order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : n < i + 1))
    ((le_add_self : ((i + 1 : ℕ) : ℕ∞) ≤ _ + (i + 1)).trans le_self_add)

private theorem multipliable_weighted (a : ℚ) :
    Multipliable (fun i : ℕ => (1 + C a * X ^ (i + 1)) ^ (i + 1)) := by
  have heq : (fun i : ℕ => (1 + C a * X ^ (i + 1)) ^ (i + 1)) =
      fun i => 1 + ((1 + C a * X ^ (i + 1)) ^ (i + 1) - 1) := by
    funext i
    ring
  rw [heq]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨g, hg⟩ := sub_one_dvd_pow_sub_one (1 + C a * X ^ (i + 1) : ℚ⟦X⟧) (i + 1)
  rw [hg]
  simp only [add_sub_cancel_left, order_mul, order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : n < i + 1))
    ((le_add_self : ((i + 1 : ℕ) : ℕ∞) ≤ _ + (i + 1)).trans le_self_add)

private theorem weighted_generating_function (a : ℚ) :
    (∑' i : ℕ, (i + 1 : ℚ⟦X⟧) * C a * X ^ (i + 1) *
      (1 + C a * X ^ (i + 1))⁻¹) =
        (∏' i : ℕ, (1 + C a * X ^ (i + 1)) ^ (i + 1))⁻¹ *
          PowerSeries.mk (fun n =>
            ∑ s ∈ (nColorPartitions n).filter Multiset.Nodup, (s.card : ℚ) * a ^ s.card) := by
  let P : ℚ⟦X⟧ := ∏' i : ℕ, (1 + C a * X ^ (i + 1)) ^ (i + 1)
  let L : ℚ⟦X⟧ := ∑' i : ℕ, (i + 1 : ℚ⟦X⟧) * C a * X ^ (i + 1) *
    (1 + C a * X ^ (i + 1))⁻¹
  have hp := (multipliable_weighted a).tendsto_prod_tprod_nat
  have hPL : P * L = PowerSeries.mk (fun n =>
      ∑ s ∈ (nColorPartitions n).filter Multiset.Nodup, (s.card : ℚ) * a ^ s.card) := by
    apply tendsto_nhds_unique (l := atTop (α := ℕ))
    · simpa only [← finite_weighted_identity] using
        hp.mul (summable_weighted a).hasSum.tendsto_sum_nat
    · apply (tendsto_iff_coeff_tendsto ℚ _ _ _).mpr
      intro n
      simp only [coeff_mk]
      exact tendsto_atTop_of_eventually_const (fun N hN => weighted_coeff_stable a N n hN)
  have hp0 : constantCoeff P = 1 := by
    have ht := (continuous_constantCoeff ℚ).tendsto P |>.comp hp
    have hc : ∀ N : ℕ, constantCoeff
        (∏ i ∈ range N, (1 + C a * X ^ (i + 1)) ^ (i + 1) : ℚ⟦X⟧) = 1 := by
      intro N
      simp
    simp only [Function.comp_def, hc] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  change L = P⁻¹ * _
  rw [← hPL, ← mul_assoc, PowerSeries.inv_mul_cancel P (by rw [hp0]; norm_num), one_mul]

private theorem parity_weights (n : ℕ) :
    (∑ s ∈ (nColorPartitions n).filter Multiset.Nodup, (s.card : ℚ)) =
      ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℚ) +
      ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℚ) := by
  simp only [Nat.cast_sum]
  simpa only [filter_filter, Nat.not_odd_iff_even] using
    (sum_filter_add_sum_filter_not ((nColorPartitions n).filter Multiset.Nodup)
      (fun s => Odd s.card) (fun s => (s.card : ℚ))).symm

private theorem signed_parity_weights (n : ℕ) :
    -(∑ s ∈ (nColorPartitions n).filter Multiset.Nodup,
      (s.card : ℚ) * (-1 : ℚ) ^ s.card) =
      ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℚ) -
      ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℚ) := by
  rw [← sum_filter_add_sum_filter_not ((nColorPartitions n).filter Multiset.Nodup)
    (fun s => Odd s.card)]
  have ho : (∑ s ∈ ((nColorPartitions n).filter Multiset.Nodup).filter (fun s => Odd s.card),
      (s.card : ℚ) * (-1 : ℚ) ^ s.card) =
        -((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℚ) := by
    rw [Nat.cast_sum, ← sum_neg_distrib]
    simp only [filter_filter]
    refine sum_congr rfl fun s hs => ?_
    rw [(mem_filter.mp hs).2.2.neg_one_pow]
    ring
  have he : (∑ s ∈ ((nColorPartitions n).filter Multiset.Nodup).filter (fun s => ¬Odd s.card),
      (s.card : ℚ) * (-1 : ℚ) ^ s.card) =
        ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℚ) := by
    simp only [filter_filter, Nat.not_odd_iff_even]
    rw [Nat.cast_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [(mem_filter.mp hs).2.2.neg_one_pow, mul_one]
  rw [ho, he]
  ring

@[expose] public section

/-- **Generating functions for the parts of distinct $n$-color partitions.** Call an $n$-color
partition distinct when no colored part occurs more than once, and let $C_o(D, m)$ (resp.
$C_e(D, m)$) be the total number of parts over the distinct $n$-color partitions of $m$ with an
odd (resp. even) number of parts. Then, as formal power series in $q$ over $\mathbb{Q}$, with
infinite sums and products taken coefficientwise, both
$$
\sum_{m \ge 1} \frac{m q^m}{1 + q^m} =
\Big(\prod_{m \ge 1} (1 + q^m)^m\Big)^{-1} \sum_{m \ge 0} \big(C_o(D, m) + C_e(D, m)\big) q^m
$$
and
$$
\sum_{m \ge 1} \frac{m q^m}{1 - q^m} =
\Big(\prod_{m \ge 1} (1 - q^m)^m\Big)^{-1} \sum_{m \ge 0} \big(C_o(D, m) - C_e(D, m)\big) q^m
$$
hold.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 8 (`integers-2025-A94-thm-8`). -/
public theorem nColor_distinctTotalParts_generatingFunction :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 + X ^ (m + 1))⁻¹ =
        (∏' m : ℕ, (1 + X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧)⁻¹ *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℚ) +
              ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Even s.card),
                s.card : ℕ) : ℚ)) ∧
      ∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 - X ^ (m + 1))⁻¹ =
        (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧)⁻¹ *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℚ) -
              ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℚ)
    := by
  constructor
  · have h := weighted_generating_function 1
    have hseries : PowerSeries.mk (fun n =>
        ∑ s ∈ (nColorPartitions n).filter Multiset.Nodup, (s.card : ℚ) * (1 : ℚ) ^ s.card) =
          PowerSeries.mk (fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℚ) +
            ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Even s.card),
              s.card : ℕ) : ℚ)) := by
      ext n
      simpa only [coeff_mk, one_pow, mul_one] using parity_weights n
    rw [hseries] at h
    simpa only [map_one, mul_one, one_mul, Nat.cast_add, Nat.cast_one] using h
  · have h := congrArg Neg.neg (weighted_generating_function (-1))
    have hseries : -(PowerSeries.mk (fun n =>
        ∑ s ∈ (nColorPartitions n).filter Multiset.Nodup, (s.card : ℚ) * (-1 : ℚ) ^ s.card)) =
          PowerSeries.mk (fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℚ) -
            ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Even s.card),
              s.card : ℕ) : ℚ)) := by
      ext n
      simpa only [map_neg, coeff_mk] using signed_parity_weights n
    rw [← mul_neg, hseries] at h
    simpa only [map_neg, map_one, neg_mul, one_mul, mul_one, mul_neg, neg_neg, tsum_neg,
      sub_eq_add_neg, Nat.cast_add, Nat.cast_one] using h

end

end MetaMathlibExt
