/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Parts of n-color partitions into odd parts, by parity of the number of parts

We prove the two generating-function identities for the total number of parts, counted with
multiplicity, over the n-color partitions of each integer into odd parts, split by the parity
of the number of parts. The first identity adds the odd and even counts back to the total
number of parts. The second identity is the signed version: over a finite palette of colors,
removing one copy of a new color gives a recurrence whose solution contributes one signed
geometric term per color; restricting to the odd-size palette and passing to the limit gives
the identity of formal power series.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS **25** (2025), Article A94, Theorem 12.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace nColor_oddPartitionParts_byParity

open Finset Filter PowerSeries.WithPiTopology
open scoped Topology

-- The sign `(-1)` to the number of parts, and the number of parts with the opposite
-- sign (positive for an odd number of parts, negative for an even number).
private def signWeight (s : Multiset (ℕ × ℕ)) : ℚ := (-1) ^ s.card

private def signedCard (s : Multiset (ℕ × ℕ)) : ℚ := -signWeight s * s.card

-- Adding one part negates the sign.
private lemma signWeight_cons (c : ℕ × ℕ) (s : Multiset (ℕ × ℕ)) :
    signWeight (c ::ₘ s) = -signWeight s := by
  simp only [signWeight, Multiset.card_cons, pow_succ]
  ring

-- Adding one part negates the signed count and adds the new sign.
private lemma signedCard_cons (c : ℕ × ℕ) (s : Multiset (ℕ × ℕ)) :
    signedCard (c ::ₘ s) = -signedCard s + signWeight s := by
  simp only [signedCard, signWeight, Multiset.card_cons, pow_succ]
  push_cast
  ring

/-- Generating series of the sign weights over a finite palette of parts. -/
private noncomputable def signSeries (S : Finset (ℕ × ℕ)) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, signWeight s

/-- Generating series of the signed part counts over a finite palette of parts. -/
private noncomputable def signedSeries (S : Finset (ℕ × ℕ)) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, signedCard s

/-- Adding a new color splits the finite generating series into the old series and the
shifted series of the partitions that use the new color. -/
private lemma finite_insert_split {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hc : c ∉ S) (hpos : ∀ p ∈ insert c S, 0 < p.1) (f : Multiset (ℕ × ℕ) → ℚ) :
    (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, f s) =
      (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, f s) +
        X ^ c.1 * (PowerSeries.mk fun n =>
          ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, f (c ::ₘ s)) := by
  classical
  have hmem : ∀ (T : Finset (ℕ × ℕ)) (_ : ∀ p ∈ T, 0 < p.1) (n : ℕ)
      (s : Multiset (ℕ × ℕ)),
      s ∈ multisetsWithSizeSum T.toList n ↔
        (∀ p ∈ s, p ∈ T) ∧ (s.map Prod.fst).sum = n := by
    intro T hT n s
    rw [mem_multisetsWithSizeSum _
      (fun p hp => by have h := hT p (Finset.mem_toList.mp hp); omega) n s]
    simp only [Finset.mem_toList]
  ext n
  rw [map_add, coeff_X_pow_mul']
  simp only [coeff_mk]
  have hS : ∀ p ∈ S, 0 < p.1 := fun p hp => hpos p (mem_insert_of_mem hp)
  have without : (multisetsWithSizeSum (insert c S).toList n).filter (fun s => c ∉ s) =
      multisetsWithSizeSum S.toList n := by
    ext s
    simp only [mem_filter, hmem _ hpos, hmem _ hS, mem_insert]
    grind
  have partitionSum := sum_filter_add_sum_filter_not
    (multisetsWithSizeSum (insert c S).toList n) (fun s => c ∈ s) f
  rw [without, add_comm] at partitionSum
  rw [← partitionSum]
  congr 1
  by_cases hn : c.1 ≤ n
  · simp only [hn, ↓reduceIte]
    let addCopy : Multiset (ℕ × ℕ) ↪ Multiset (ℕ × ℕ) :=
      ⟨Multiset.cons c, fun _ _ => (Multiset.cons_inj_right c).mp⟩
    have keep : (multisetsWithSizeSum (insert c S).toList n).filter (fun s => c ∈ s) =
        (multisetsWithSizeSum (insert c S).toList (n - c.1)).map addCopy := by
      ext s
      simp only [mem_filter, Finset.mem_map, hmem _ hpos]
      constructor
      · rintro ⟨⟨hall, hsum⟩, hmem⟩
        obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
        simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons] at hall hsum
        exact ⟨t, ⟨hall.2, by omega⟩, rfl⟩
      · rintro ⟨t, ⟨hall, hsum⟩, rfl⟩
        change ((∀ p ∈ c ::ₘ t, p ∈ insert c S) ∧ _) ∧ c ∈ c ::ₘ t
        refine ⟨⟨Multiset.forall_mem_cons.mpr ⟨mem_insert_self .., hall⟩, ?_⟩,
          Multiset.mem_cons_self ..⟩
        change ((c ::ₘ t).map Prod.fst).sum = n
        simp [hsum, Nat.add_sub_of_le hn]
    rw [keep, sum_map]
    rfl
  · simp only [hn, ↓reduceIte]
    apply sum_eq_zero
    intro s hs
    obtain ⟨hs, hcs⟩ := mem_filter.mp hs
    have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hcs)
    rw [((hmem _ hpos n s).mp hs).2] at hle
    exact (hn hle).elim

private lemma signSeries_cons (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    (PowerSeries.mk fun n =>
      ∑ s ∈ multisetsWithSizeSum S.toList n, signWeight (c ::ₘ s)) =
      -signSeries S := by
  ext n
  simp only [signSeries, coeff_mk, signWeight_cons, sum_neg_distrib, map_neg]

private lemma signedSeries_cons (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    (PowerSeries.mk fun n =>
      ∑ s ∈ multisetsWithSizeSum S.toList n, signedCard (c ::ₘ s)) =
      -signedSeries S + signSeries S := by
  ext n
  simp only [signedSeries, signSeries, coeff_mk, signedCard_cons, sum_add_distrib,
    sum_neg_distrib, map_add, map_neg]

private noncomputable def sterm (k : ℕ) : ℚ⟦X⟧ := X ^ k * (1 + X ^ k)⁻¹

/-- A finite palette contributes one signed geometric term for each color. -/
private lemma finite_signed_identity (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, 0 < c.1) :
    (∏ c ∈ S, (1 + X ^ c.1 : ℚ⟦X⟧)) * signSeries S = 1 ∧
      (∏ c ∈ S, (1 + X ^ c.1 : ℚ⟦X⟧)) * signedSeries S =
        ∑ c ∈ S, sterm c.1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, one_mul, sum_empty]
    constructor <;> ext n <;> cases n <;>
      simp [signSeries, signedSeries, multisetsWithSizeSum, signWeight, signedCard]
  | @insert c S hc ih =>
    obtain ⟨count, marked⟩ := ih (fun p hp => hS p (mem_insert_of_mem hp))
    let D := ∏ p ∈ S, (1 + X ^ p.1 : ℚ⟦X⟧)
    let x : ℚ⟦X⟧ := X ^ c.1
    have recCount := finite_insert_split hc hS signWeight
    rw [signSeries_cons] at recCount
    have recCount' : signSeries (insert c S) =
        signSeries S + X ^ c.1 * (-signSeries (insert c S)) := recCount
    have unmark : (1 + x) * signSeries (insert c S) = signSeries S := by
      linear_combination recCount'
    rw [prod_insert hc, sum_insert hc]
    change (1 + x) * D * _ = 1 ∧ (1 + x) * D * _ = _
    have count' : (1 + x) * D * signSeries (insert c S) = 1 := by
      rwa [mul_right_comm, unmark, mul_comm]
    refine ⟨count', ?_⟩
    have recSigned := finite_insert_split hc hS signedCard
    rw [signedSeries_cons] at recSigned
    have recSigned' : signedSeries (insert c S) = signedSeries S +
        X ^ c.1 * (-signedSeries (insert c S) + signSeries (insert c S)) := recSigned
    have inv : (1 + x)⁻¹ * (1 + x) = 1 := by
      apply PowerSeries.inv_mul_cancel
      have hk := hS c (mem_insert_self ..)
      simp [x, Nat.ne_of_gt hk]
    rw [← marked]
    change (1 + x) * D * _ = x * (1 + x)⁻¹ + D * _
    linear_combination D * recSigned' + x * (1 + x)⁻¹ * count' -
      x * D * signSeries (insert c S) * inv

/-- The colored part of odd size `2 * i + 1` in color `j + 1`. -/
private def oddPart (i j : ℕ) : ℕ × ℕ := (2 * i + 1, j + 1)

/-- The colors of odd size `2 * i + 1`, indexed by their second component. -/
private def oddEmbed (i : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨oddPart i, fun _ _ h => by simpa [oddPart] using h⟩

private lemma oddEmbed_apply (i j : ℕ) : oddEmbed i j = (2 * i + 1, j + 1) := rfl

private def oddFiber (i : ℕ) : Finset (ℕ × ℕ) := (range (2 * i + 1)).map (oddEmbed i)

/-- The palette of all colors of odd size below `2 * N`. -/
private def oddFibers (N : ℕ) : Finset (ℕ × ℕ) := (range N).biUnion oddFiber

private lemma oddFiber_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (oddFiber i) (oddFiber j) := by
  rw [Finset.disjoint_left]
  intro c hi hj
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨b, _, he⟩ := Finset.mem_map.mp hj
  change (2 * j + 1, b + 1) = (2 * i + 1, a + 1) at he
  have hfst : 2 * j + 1 = 2 * i + 1 := congrArg Prod.fst he
  exact h (by omega)

private lemma oddFibers_mem {p : ℕ × ℕ} {N : ℕ} :
    p ∈ oddFibers N ↔
      ∃ i, i < N ∧ p.1 = 2 * i + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * i + 1 := by
  simp only [oddFibers, oddFiber, mem_biUnion, mem_range, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, hi, rfl, by change 1 ≤ j + 1; omega, by change j + 1 ≤ 2 * i + 1; omega⟩
  · rintro ⟨i, hi, h1, h2, h3⟩
    refine ⟨i, hi, p.2 - 1, by omega, ?_⟩
    change oddPart i (p.2 - 1) = p
    have hj : p.2 - 1 + 1 = p.2 := by omega
    simp only [oddPart, hj, ← h1, Prod.mk.eta]

/-- Once `2 * N` reaches the total, the odd palette already sees every odd partition. -/
private lemma oddFibers_stable {n N : ℕ} (h : n ≤ 2 * N) :
    multisetsWithSizeSum (oddFibers N).toList n =
      (nColorPartitions n).filter fun s => ∀ p ∈ s, Odd p.1 := by
  classical
  have hpos : ∀ p ∈ oddFibers N, 0 < p.1 := by
    intro p hp
    obtain ⟨i, -, h1, -, -⟩ := oddFibers_mem.mp hp
    omega
  have hmem : ∀ (s : Multiset (ℕ × ℕ)),
      s ∈ multisetsWithSizeSum (oddFibers N).toList n ↔
        (∀ p ∈ s, p ∈ oddFibers N) ∧ (s.map Prod.fst).sum = n := by
    intro s
    rw [mem_multisetsWithSizeSum _
      (fun p hp => by have h := hpos p (Finset.mem_toList.mp hp); omega) n s]
    simp only [Finset.mem_toList]
  ext s
  rw [hmem s, mem_filter, mem_nColorPartitions]
  simp only [oddFibers_mem]
  constructor
  · rintro ⟨hall, hsum⟩
    refine ⟨⟨fun p hp => ?_, hsum⟩, fun p hp => ?_⟩
    · obtain ⟨i, -, h1, h2, h3⟩ := hall p hp
      exact ⟨h2, by omega⟩
    · obtain ⟨i, -, h1, -, -⟩ := hall p hp
      exact ⟨i, h1⟩
  · rintro ⟨⟨hall, hsum⟩, ho⟩
    refine ⟨fun p hp => ?_, hsum⟩
    obtain ⟨hlo, hhi⟩ := hall p hp
    obtain ⟨i, h1⟩ := ho p hp
    have hle : p.1 ≤ 2 * N :=
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)).trans
        (hsum.le.trans h)
    exact ⟨i, by omega, h1, hlo, by omega⟩

private noncomputable def sfactor (i : ℕ) : ℚ⟦X⟧ := (1 + X ^ (i + 1)) ^ (i + 1)

private noncomputable def osignedSummand (i : ℕ) : ℚ⟦X⟧ :=
  ((2 * i + 1 : ℕ) : ℚ⟦X⟧) * sterm (2 * i + 1)

private lemma osigned_bounded_identity (N : ℕ) :
    (∏ i ∈ range N, sfactor (2 * i)) * signedSeries (oddFibers N) =
      ∑ i ∈ range N, osignedSummand i := by
  classical
  have h := (finite_signed_identity (oddFibers N) (fun p hp => by
    obtain ⟨i, -, h1, -, -⟩ := oddFibers_mem.mp hp
    omega)).2
  have hd : (range N : Set ℕ).PairwiseDisjoint oddFiber :=
    fun _ _ _ _ hij => oddFiber_disjoint hij
  unfold oddFibers at h
  rw [Finset.prod_biUnion hd, Finset.sum_biUnion hd] at h
  simp only [oddFiber, prod_map, sum_map, oddEmbed_apply, prod_const, card_range] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  change (∑ _j ∈ range (2 * i + 1), sterm (2 * i + 1)) = _
  rw [sum_const, card_range, nsmul_eq_mul]
  rfl

private lemma summable_scaled_sterms {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Summable (fun i => (f i : ℚ⟦X⟧) * sterm (f i)) := by
  apply summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [tendsto_atTop.1 hf (n + 1)] with i hi
  have h : (n : ℕ∞) < (f i : ℕ∞) := by exact_mod_cast (show n < f i by omega)
  apply h.trans_le
  rw [sterm, order_mul, order_mul, order_X_pow]
  exact le_self_add.trans le_add_self

private lemma summable_osignedSummand : Summable osignedSummand :=
  summable_scaled_sterms (tendsto_atTop_mono (fun i => show i ≤ 2 * i + 1 by omega) tendsto_id)

private lemma multipliable_sfactors {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Multipliable (fun i => sfactor (f i)) := by
  have heq : (fun i => sfactor (f i)) = fun i => 1 + (sfactor (f i) - 1) := by ext1 i; ring
  rw [heq]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [tendsto_atTop.1 hf n] with i hi
  obtain ⟨g, hg⟩ := sub_one_dvd_pow_sub_one (1 + X ^ (f i + 1) : ℚ⟦X⟧) (f i + 1)
  change (n : ℕ∞) < ((1 + X ^ (f i + 1) : ℚ⟦X⟧) ^ (f i + 1) - 1).order
  rw [hg, show (1 + X ^ (f i + 1) : ℚ⟦X⟧) - 1 = X ^ (f i + 1) by ring,
    order_mul, order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast (show n < f i + 1 by omega)) le_self_add

private lemma multipliable_oddSFactor : Multipliable (fun i : ℕ => sfactor (2 * i)) :=
  multipliable_sfactors (tendsto_atTop_mono (fun i => show i ≤ 2 * i by omega) tendsto_id)

-- Odd partitions split by the parity of the number of parts.
private lemma filter_odd_card (n : ℕ) :
    ((nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1)).filter (fun s => Odd s.card)
      = (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card) := by
  ext s
  simp only [mem_filter]
  tauto

private lemma filter_not_odd_card (n : ℕ) :
    ((nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1)).filter (fun s => ¬ Odd s.card)
      = (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card) := by
  ext s
  simp only [mem_filter, Nat.not_odd_iff_even]
  tauto

private lemma signedCard_of_odd {s : Multiset (ℕ × ℕ)} (hs : Odd s.card) :
    signedCard s = s.card := by
  simp only [signedCard, signWeight, hs.neg_one_pow]
  ring

private lemma signedCard_of_even {s : Multiset (ℕ × ℕ)} (hs : Even s.card) :
    signedCard s = -(s.card : ℚ) := by
  simp only [signedCard, signWeight, hs.neg_one_pow]
  ring

-- The total number of parts splits by parity of the number of parts.
private lemma sum_card_split (n : ℕ) :
    ((∑ s ∈ (nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1), s.card : ℕ) : ℚ)
      = ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card),
          s.card : ℕ) : ℚ)
      + ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
          s.card : ℕ) : ℚ) := by
  classical
  rw [← Nat.cast_add]
  congr 1
  rw [← filter_odd_card n, ← filter_not_odd_card n]
  exact (sum_filter_add_sum_filter_not
    (s := (nColorPartitions n).filter fun s => ∀ p ∈ s, Odd p.1)
    (fun s => Odd s.card) (fun s => s.card)).symm

-- The signed total is the difference of the odd and even counts.
private lemma sum_signedCard_split (n : ℕ) :
    (∑ s ∈ (nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1), signedCard s)
      = ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card),
          s.card : ℕ) : ℚ)
      - ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
          s.card : ℕ) : ℚ) := by
  classical
  have ho : ∀ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card),
      signedCard s = (s.card : ℚ) := by
    intro s hs
    exact signedCard_of_odd (mem_filter.mp hs).2.2
  have he : ∀ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
      signedCard s = -((s.card : ℕ) : ℚ) := by
    intro s hs
    exact signedCard_of_even (mem_filter.mp hs).2.2
  calc (∑ s ∈ (nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1), signedCard s)
      = (∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card),
          signedCard s)
        + (∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
          signedCard s) := by
        rw [← filter_odd_card n, ← filter_not_odd_card n]
        exact (sum_filter_add_sum_filter_not
          (s := (nColorPartitions n).filter fun s => ∀ p ∈ s, Odd p.1)
          (fun s => Odd s.card) signedCard).symm
    _ = _ := by
        rw [Finset.sum_congr rfl ho, Finset.sum_congr rfl he, ← Nat.cast_sum,
          Finset.sum_neg_distrib, ← Nat.cast_sum, sub_eq_add_neg]

end nColor_oddPartitionParts_byParity

open nColor_oddPartitionParts_byParity

@[expose] public section

/-- **Parts of n-color partitions into odd parts, by parity of the number of parts.** For
$i \ge 0$ let $U_o(i)$ (resp. $U_e(i)$) be the total number of parts, counted with multiplicity,
over the $n$-color partitions of $i$ into odd parts (every part has odd size) that have an odd
(resp. even) number of parts. Then in the ring $\mathbb{Q}[[q]]$ of formal power series, with
infinite sums and products taken coefficientwise,
$$
\sum_{m \ge 0} \frac{(2m+1)\,q^{2m+1}}{1 - q^{2m+1}} =
\prod_{m \ge 0} (1 - q^{2m+1})^{2m+1} \sum_{i \ge 0} \bigl(U_o(i) + U_e(i)\bigr) q^i
$$
and
$$
\sum_{m \ge 0} \frac{(2m+1)\,q^{2m+1}}{1 + q^{2m+1}} =
\prod_{m \ge 0} (1 + q^{2m+1})^{2m+1} \sum_{i \ge 0} \bigl(U_o(i) - U_e(i)\bigr) q^i.
$$

The paper's printed definition swaps the subscripts ($U_e$ for an odd number of parts); with it
the second identity fails at $q^1$: the left side has coefficient $1$, the right side
$U_o(1) - U_e(1) = 0 - 1 = -1$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 12 (`integers-2025-A94-thm-12`). -/
public theorem nColor_oddPartitionParts_byParity_generatingFunction :
    (∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 - X ^ (2 * m + 1))⁻¹ =
        (∏' m : ℕ, (1 - X ^ (2 * m + 1)) ^ (2 * m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℚ) +
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℚ)) ∧
      ∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 + X ^ (2 * m + 1))⁻¹ =
        (∏' m : ℕ, (1 + X ^ (2 * m + 1)) ^ (2 * m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℚ) -
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℚ)
    := by
  constructor
  · have h9 := nColor_oddPartitionParts_generatingFunction
    refine h9.trans ?_
    congr 1
    ext n
    simp only [coeff_mk]
    exact sum_card_split n
  · have marked : Filter.Tendsto (fun N => signedSeries (oddFibers N)) Filter.atTop
        (nhds (PowerSeries.mk fun n => ∑ s ∈ (nColorPartitions n).filter
          (fun s => ∀ p ∈ s, Odd p.1), signedCard s)) := by
      apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ..).mpr
      intro n
      apply tendsto_atTop_of_eventually_const (i₀ := n)
      intro N hN
      simp [signedSeries, oddFibers_stable (show n ≤ 2 * N by omega)]
    have limit := multipliable_oddSFactor.tendsto_prod_tprod_nat.mul marked
    have sums := summable_osignedSummand.hasSum.tendsto_sum_nat
    have heq := tendsto_nhds_unique sums (limit.congr fun N => osigned_bounded_identity N)
    simpa only [osignedSummand, sfactor, sterm, mul_assoc, sum_signedCard_split] using heq

end

end MetaMathlibExt
