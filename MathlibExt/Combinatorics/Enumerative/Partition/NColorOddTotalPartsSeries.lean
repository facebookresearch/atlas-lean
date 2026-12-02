/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import all MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Tactic.LinearCombination

/-! # Marked parts in colored partitions with odd sizes -/

namespace MetaMathlibExt
open Finset PowerSeries Filter Topology PowerSeries.WithPiTopology
open scoped BigOperators PowerSeries.WithPiTopology
open nColor_evenParts_generatingFunction

private def cardWeight (s : Multiset (ℕ × ℕ)) : ℚ := s.card

private lemma finite_card_identity (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, 0 < c.1) :
    (∏ c ∈ S, (1 - X ^ c.1 : ℚ⟦X⟧)) * series S cardWeight =
      ∑ c ∈ S, term c.1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, one_mul, sum_empty]
    ext n
    cases n <;> simp [series, bounded, multisetsWithSizeSum, cardWeight]
  | @insert c S hc ih =>
    have marked := ih (fun p hp => hS p (mem_insert_of_mem hp))
    let D := ∏ p ∈ S, (1 - X ^ p.1 : ℚ⟦X⟧)
    let x : ℚ⟦X⟧ := X ^ c.1
    have count' := (finite_identity (insert c S) hS).1
    rw [prod_insert hc] at count'
    change (1 - x) * D * series (insert c S) (fun _ => 1) = 1 at count'
    have recMarked := series_insert hc hS cardWeight
    have addOne : series (insert c S) (fun s => cardWeight (c ::ₘ s)) =
        series (insert c S) cardWeight + series (insert c S) (fun _ => 1) := by
      ext n
      simp [series, cardWeight, sum_add_distrib]
    rw [addOne] at recMarked
    have inv : (1 - x)⁻¹ * (1 - x) = 1 := by
      apply PowerSeries.inv_mul_cancel
      have hk := hS c (mem_insert_self ..)
      simp [x, Nat.ne_of_gt hk]
    rw [prod_insert hc, sum_insert hc, ← marked]
    change (1 - x) * D * _ = x * (1 - x)⁻¹ + D * _
    linear_combination D * recMarked + x * (1 - x)⁻¹ * count' -
      x * D * series (insert c S) (fun _ => 1) * inv

private def oddPalette (N : ℕ) : Finset (ℕ × ℕ) :=
  (range N).biUnion fun i => colors (2 * i)

private lemma mem_oddPalette {p : ℕ × ℕ} {N : ℕ} :
    p ∈ oddPalette N ↔ p ∈ palette (2 * N) ∧ Odd p.1 := by
  classical
  constructor
  · intro hp
    obtain ⟨i, hi, hc⟩ := mem_biUnion.mp hp
    refine ⟨mem_biUnion.mpr ⟨2 * i, mem_range.mpr ?_, hc⟩, ?_⟩
    · have := mem_range.mp hi
      omega
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hc
      exact ⟨i, rfl⟩
  · rintro ⟨hp, ⟨i, hi⟩⟩
    obtain ⟨j, hj, hc⟩ := mem_biUnion.mp hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hc
    change j + 1 = 2 * i + 1 at hi
    have hji : j = 2 * i := by omega
    subst j
    refine mem_biUnion.mpr ⟨i, mem_range.mpr ?_, Finset.mem_map.mpr ⟨k, hk, rfl⟩⟩
    have := mem_range.mp hj
    omega

private lemma odd_bounded_stable {n N : ℕ} (h : n ≤ 2 * N) :
    bounded (oddPalette N) n =
      (nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1) := by
  classical
  have hN : ∀ p ∈ palette (2 * N), 0 < p.1 := by
    intro p hp
    have := mem_palette.mp hp
    omega
  have hO : ∀ p ∈ oddPalette N, 0 < p.1 := fun p hp => hN p (mem_oddPalette.mp hp).1
  rw [← bounded_stable h]
  ext s
  simp only [mem_filter, mem_bounded hO, mem_bounded hN, mem_oddPalette]
  constructor
  · rintro ⟨hall, hsum⟩
    exact ⟨⟨fun p hp => (hall p hp).1, hsum⟩, fun p hp => (hall p hp).2⟩
  · rintro ⟨⟨hall, hsum⟩, ho⟩
    exact ⟨fun p hp => ⟨hall p hp, ho p hp⟩, hsum⟩

private noncomputable def oddSummand (i : ℕ) : ℚ⟦X⟧ :=
  ((2 * i + 1 : ℕ) : ℚ⟦X⟧) * term (2 * i + 1)

private lemma odd_bounded_identity (N : ℕ) :
    (∏ i ∈ range N, factor (2 * i)) * series (oddPalette N) cardWeight =
      ∑ i ∈ range N, oddSummand i := by
  classical
  have h := finite_card_identity (oddPalette N) (fun p hp => by
    have := mem_palette.mp (mem_oddPalette.mp hp).1
    omega)
  have hd : (range N : Set ℕ).PairwiseDisjoint (fun i => colors (2 * i)) :=
    fun _ _ _ _ hij => disjoint_colors (by omega)
  unfold oddPalette at h
  rw [Finset.prod_biUnion hd, Finset.sum_biUnion hd] at h
  simp only [colors, prod_map, sum_map, color_apply, prod_const, card_range] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  change (∑ _j ∈ range (2 * i + 1), term (2 * i + 1)) = _
  rw [sum_const, card_range, nsmul_eq_mul]
  rfl

private lemma summable_oddSummand : Summable oddSummand := by
  apply summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  have h : (n : ℕ∞) < ((2 * i + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast (show n < 2 * i + 1 by omega)
  apply h.trans_le
  rw [oddSummand, term, order_mul, order_mul, order_X_pow]
  exact le_self_add.trans le_add_self

private lemma multipliable_oddFactor : Multipliable (fun i : ℕ => factor (2 * i)) := by
  have heq : (fun i : ℕ => factor (2 * i)) = fun i => 1 + (factor (2 * i) - 1) := by
    funext i
    ring
  rw [heq]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨g, hg⟩ := sub_one_dvd_pow_sub_one (1 - X ^ (2 * i + 1) : ℚ⟦X⟧) (2 * i + 1)
  change (n : ℕ∞) < ((1 - X ^ (2 * i + 1) : ℚ⟦X⟧) ^ (2 * i + 1) - 1).order
  rw [hg, show (1 - X ^ (2 * i + 1) : ℚ⟦X⟧) - 1 = -X ^ (2 * i + 1) by ring,
    order_mul, order_neg, order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast (show n < 2 * i + 1 by omega)) le_self_add

/-- **Generating function for the number of parts in n-color partitions into odd parts.** For
$i \ge 0$ let $Q(O, i)$ be the total number of parts, counted with multiplicity, over the
$n$-color partitions of $i$ into odd parts (every part has odd size). Then in the ring
$\mathbb{Q}[[q]]$ of formal power series, with infinite sums and products taken coefficientwise,
$$
\sum_{m \ge 0} \frac{(2m+1)\,q^{2m+1}}{1 - q^{2m+1}} =
\prod_{m \ge 0} (1 - q^{2m+1})^{2m+1} \sum_{i \ge 0} Q(O, i)\, q^i.
$$

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 9 (`integers-2025-A94-thm-9`). -/
public theorem nColor_oddPartitionParts_generatingFunction :
    ∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 - X ^ (2 * m + 1))⁻¹ =
      (∏' m : ℕ, (1 - X ^ (2 * m + 1)) ^ (2 * m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n =>
          ((∑ s ∈ (nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1), s.card : ℕ) : ℚ) := by
  have marked : Tendsto (fun N => series (oddPalette N) cardWeight) atTop
      (𝓝 (PowerSeries.mk fun n => ∑ s ∈ (nColorPartitions n).filter
        (fun s => ∀ p ∈ s, Odd p.1), cardWeight s)) := by
    apply (tendsto_iff_coeff_tendsto ..).mpr
    intro n
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro N hN
    simp [series, odd_bounded_stable (show n ≤ 2 * N by omega)]
  have limit := multipliable_oddFactor.tendsto_prod_tprod_nat.mul marked
  have sums := summable_oddSummand.hasSum.tendsto_sum_nat
  have heq := tendsto_nhds_unique sums (limit.congr fun N => odd_bounded_identity N)
  simpa [oddSummand, factor, term, mul_assoc, cardWeight] using heq

end MetaMathlibExt
