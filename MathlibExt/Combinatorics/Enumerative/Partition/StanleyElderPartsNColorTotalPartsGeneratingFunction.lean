/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts

/-!
# Generating functions for the total number of parts of `n`-color partitions

For `m ≥ 0` let `T_o(m)` (resp. `T_e(m)`) be the total number of parts, counted with
multiplicity, over the `n`-color partitions of `m` having an odd (resp. even) number of parts.
The main theorem proves the two generating-function identities: the unsigned one, where the
Euler product `∏_{m ≥ 1} (1 - q^m)^m` multiplies the series of `T_o(m) + T_e(m)`, and the
signed one, where `∏_{m ≥ 1} (1 + q^m)^m` multiplies the series of `T_o(m) - T_e(m)`.

The proof follows the finite Euler-product argument. For a finite palette of colors, removing
one copy of a new color gives a recurrence for the counting series, which yields the finite
identity; letting the palette grow gives each identity of formal power series.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS **25** (2025), Article A94, Theorem 3.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace nColor_totalParts_generatingFunction

open Finset Filter PowerSeries.WithPiTopology
open scoped Topology

/-- The total number of parts, counted with multiplicity. -/
private def totCount (s : Multiset (ℕ × ℕ)) : ℚ := s.card

/-- The alternating sign of a partition, for the signed (odd-minus-even) count. -/
private def wSign (s : Multiset (ℕ × ℕ)) : ℚ := (-1 : ℚ) ^ s.card

/-- The signed part count: `+card` for an odd number of parts, `-card` for even. -/
private def gSign (s : Multiset (ℕ × ℕ)) : ℚ := -((-1 : ℚ) ^ s.card * s.card)

private noncomputable def termPlus (k : ℕ) : ℚ⟦X⟧ := X ^ k * (1 + X ^ k)⁻¹

/-- The finite Euler product cancels the counting series. For the series weighted by the
total number of parts, one geometric contribution survives for each color. -/
private lemma finite_identity_total (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, 0 < c.1) :
    (∏ c ∈ S, (1 - X ^ c.1 : ℚ⟦X⟧)) *
        (PowerSeries.mk fun n => ∑ _ ∈ multisetsWithSizeSum S.toList n, (1 : ℚ)) = 1 ∧
      (∏ c ∈ S, (1 - X ^ c.1 : ℚ⟦X⟧)) *
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, totCount s) =
        ∑ c ∈ S, X ^ c.1 * (1 - X ^ c.1)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, one_mul, sum_empty]
    constructor <;> ext n <;> cases n <;>
      simp [coeff_mk, multisetsWithSizeSum, totCount]
  | @insert c S hc ih =>
    obtain ⟨count, marked⟩ := ih (fun p hp => hS p (mem_insert_of_mem hp))
    -- Removing one copy of the new color accounts for all partitions using it.
    have insertRec : ∀ f : Multiset (ℕ × ℕ) → ℚ,
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, f s) =
          (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, f s) +
            X ^ c.1 * (PowerSeries.mk fun n =>
              ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, f (c ::ₘ s)) := by
      intro f
      ext n
      rw [map_add, coeff_X_pow_mul']
      simp only [coeff_mk]
      have hS' : ∀ p ∈ S, 0 < p.1 := fun p hp => hS p (mem_insert_of_mem hp)
      have memB : ∀ (T : Finset (ℕ × ℕ)) (hT : ∀ p ∈ T, 0 < p.1) (m : ℕ)
          (s : Multiset (ℕ × ℕ)),
          s ∈ multisetsWithSizeSum T.toList m ↔
            (∀ d ∈ s, d ∈ T) ∧ (s.map Prod.fst).sum = m := by
        intro T hT m s
        simpa using
          mem_multisetsWithSizeSum T.toList (fun p hp => hT p (Finset.mem_toList.mp hp)) m s
      have without :
          (multisetsWithSizeSum (insert c S).toList n).filter (fun s => c ∉ s) =
            multisetsWithSizeSum S.toList n := by
        ext s
        simp only [mem_filter, memB _ hS, memB _ hS', mem_insert]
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
        have keep :
            (multisetsWithSizeSum (insert c S).toList n).filter (fun s => c ∈ s) =
              (multisetsWithSizeSum (insert c S).toList (n - c.1)).map addCopy := by
          ext s
          simp only [mem_filter, Finset.mem_map, memB _ hS]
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
        rw [((memB (insert c S) hS n s).mp hs).2] at hle
        exact (hn hle).elim
    let D := ∏ p ∈ S, (1 - X ^ p.1 : ℚ⟦X⟧)
    let x : ℚ⟦X⟧ := X ^ c.1
    have recCount :
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, (1 : ℚ)) =
          (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, (1 : ℚ)) +
            X ^ c.1 * (PowerSeries.mk fun n =>
              ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, (1 : ℚ)) :=
      insertRec (fun _ => 1)
    have unmark : (1 - x) *
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, (1 : ℚ)) =
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, (1 : ℚ)) := by
      linear_combination recCount
    rw [prod_insert hc, sum_insert hc]
    change (1 - x) * D * _ = 1 ∧ (1 - x) * D * _ = _
    have count' : (1 - x) * D *
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, (1 : ℚ)) =
        1 := by
      rwa [mul_right_comm, unmark, mul_comm]
    refine ⟨count', ?_⟩
    have recMarked :
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, totCount s) =
          (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, totCount s) +
            X ^ c.1 * (PowerSeries.mk fun n =>
              ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, totCount (c ::ₘ s)) :=
      insertRec totCount
    have addOne : (PowerSeries.mk fun n =>
          ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, totCount (c ::ₘ s)) =
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, totCount s) +
          (PowerSeries.mk fun n =>
            ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, (1 : ℚ)) := by
      ext n
      simp [coeff_mk, totCount, Multiset.card_cons, Nat.cast_add, sum_add_distrib]
    rw [addOne] at recMarked
    have inv : (1 - x)⁻¹ * (1 - x) = 1 := by
      apply PowerSeries.inv_mul_cancel
      have hk := hS c (mem_insert_self ..)
      simp [x, Nat.ne_of_gt hk]
    rw [← marked]
    change (1 - x) * D * _ = x * (1 - x)⁻¹ + D * _
    linear_combination D * recMarked + x * (1 - x)⁻¹ * count' -
      x * D * (PowerSeries.mk fun n =>
        ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, (1 : ℚ)) * inv

/-- The finite signed Euler product cancels the alternating counting series. For the series
weighted by the signed part count, one signed geometric contribution survives per color. -/
private lemma finite_identity_signed (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, 0 < c.1) :
    (∏ c ∈ S, (1 + X ^ c.1 : ℚ⟦X⟧)) *
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, wSign s) = 1 ∧
      (∏ c ∈ S, (1 + X ^ c.1 : ℚ⟦X⟧)) *
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, gSign s) =
        ∑ c ∈ S, termPlus c.1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, one_mul, sum_empty]
    constructor <;> ext n <;> cases n <;>
      simp [coeff_mk, multisetsWithSizeSum, wSign, gSign]
  | @insert c S hc ih =>
    obtain ⟨count, marked⟩ := ih (fun p hp => hS p (mem_insert_of_mem hp))
    -- Removing one copy of the new color accounts for all partitions using it.
    have insertRec : ∀ f : Multiset (ℕ × ℕ) → ℚ,
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, f s) =
          (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, f s) +
            X ^ c.1 * (PowerSeries.mk fun n =>
              ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, f (c ::ₘ s)) := by
      intro f
      ext n
      rw [map_add, coeff_X_pow_mul']
      simp only [coeff_mk]
      have hS' : ∀ p ∈ S, 0 < p.1 := fun p hp => hS p (mem_insert_of_mem hp)
      have memB : ∀ (T : Finset (ℕ × ℕ)) (hT : ∀ p ∈ T, 0 < p.1) (m : ℕ)
          (s : Multiset (ℕ × ℕ)),
          s ∈ multisetsWithSizeSum T.toList m ↔
            (∀ d ∈ s, d ∈ T) ∧ (s.map Prod.fst).sum = m := by
        intro T hT m s
        simpa using
          mem_multisetsWithSizeSum T.toList (fun p hp => hT p (Finset.mem_toList.mp hp)) m s
      have without :
          (multisetsWithSizeSum (insert c S).toList n).filter (fun s => c ∉ s) =
            multisetsWithSizeSum S.toList n := by
        ext s
        simp only [mem_filter, memB _ hS, memB _ hS', mem_insert]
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
        have keep :
            (multisetsWithSizeSum (insert c S).toList n).filter (fun s => c ∈ s) =
              (multisetsWithSizeSum (insert c S).toList (n - c.1)).map addCopy := by
          ext s
          simp only [mem_filter, Finset.mem_map, memB _ hS]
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
        rw [((memB (insert c S) hS n s).mp hs).2] at hle
        exact (hn hle).elim
    let D := ∏ p ∈ S, (1 + X ^ p.1 : ℚ⟦X⟧)
    let x : ℚ⟦X⟧ := X ^ c.1
    have recCount :
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, wSign s) =
          (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, wSign s) +
            X ^ c.1 * (PowerSeries.mk fun n =>
              ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, wSign (c ::ₘ s)) :=
      insertRec wSign
    have hneg : ∀ s, wSign (c ::ₘ s) = -wSign s := fun s => by
      simp only [wSign, Multiset.card_cons, pow_succ]
      ring
    have addNeg : (PowerSeries.mk fun n =>
          ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, wSign (c ::ₘ s)) =
        -(PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, wSign s) := by
      simp only [hneg]
      ext n
      simp [coeff_mk, Finset.sum_neg_distrib]
    rw [addNeg] at recCount
    have unmark : (1 + x) *
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, wSign s) =
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, wSign s) := by
      linear_combination recCount
    rw [prod_insert hc, sum_insert hc]
    change (1 + x) * D * _ = 1 ∧ (1 + x) * D * _ = _
    have count' : (1 + x) * D *
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, wSign s) =
        1 := by
      rwa [mul_right_comm, unmark, mul_comm]
    refine ⟨count', ?_⟩
    have recMarked :
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, gSign s) =
          (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum S.toList n, gSign s) +
            X ^ c.1 * (PowerSeries.mk fun n =>
              ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, gSign (c ::ₘ s)) :=
      insertRec gSign
    have hpt : ∀ s, gSign (c ::ₘ s) = wSign s - gSign s := fun s => by
      simp only [gSign, wSign, Multiset.card_cons, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    have addG : (PowerSeries.mk fun n =>
          ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, gSign (c ::ₘ s)) =
        (PowerSeries.mk fun n => ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, wSign s) -
          (PowerSeries.mk fun n =>
            ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, gSign s) := by
      simp only [hpt]
      ext n
      simp [coeff_mk, sum_sub_distrib]
    rw [addG] at recMarked
    have inv : (1 + x)⁻¹ * (1 + x) = 1 := by
      apply PowerSeries.inv_mul_cancel
      have hk := hS c (mem_insert_self ..)
      simp [x, Nat.ne_of_gt hk]
    rw [← marked]
    change (1 + x) * D * _ = x * (1 + x)⁻¹ + D * _
    linear_combination D * recMarked + x * (1 + x)⁻¹ * count' -
      x * D * (PowerSeries.mk fun n =>
        ∑ s ∈ multisetsWithSizeSum (insert c S).toList n, wSign s) * inv

private noncomputable def factorPlus (i : ℕ) : ℚ⟦X⟧ := (1 + X ^ (i + 1)) ^ (i + 1)

private noncomputable def summandTot (i : ℕ) : ℚ⟦X⟧ :=
  ((i + 1 : ℕ) : ℚ⟦X⟧) * (X ^ (i + 1) * (1 - X ^ (i + 1))⁻¹)

private noncomputable def summandPlus (i : ℕ) : ℚ⟦X⟧ :=
  ((i + 1 : ℕ) : ℚ⟦X⟧) * termPlus (i + 1)

private lemma bounded_identity_total (N : ℕ) :
    (∏ i ∈ range N, (1 - X ^ (i + 1)) ^ (i + 1)) *
        (PowerSeries.mk fun n =>
          ∑ s ∈ multisetsWithSizeSum
            ((range N).biUnion fun i =>
              (range (i + 1)).map
                (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
                  ℕ ↪ ℕ × ℕ)).toList n,
            totCount s) =
      ∑ i ∈ range N, summandTot i := by
  have emb_apply : ∀ (i a : ℕ),
      ((⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)) a =
        (i + 1, a + 1) :=
    fun i a => rfl
  have memP : ∀ {c : ℕ × ℕ},
      c ∈ ((range N).biUnion fun i =>
        (range (i + 1)).map
          (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)) ↔
        1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ N := by
    intro c
    rw [← mem_nColorPartsUpTo]
    simp [nColorPartsUpTo, emb_apply]
  have h := (finite_identity_total
    ((range N).biUnion fun i =>
      (range (i + 1)).map
        (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ))
    fun p hp => by have := memP.mp hp; omega).2
  have hd : (range N : Set ℕ).PairwiseDisjoint fun i =>
      (range (i + 1)).map
        (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hi hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, _, he⟩ := Finset.mem_map.mp hj
    change (j + 1, b + 1) = (i + 1, a + 1) at he
    exact hij (by simpa using congrArg Prod.fst he.symm)
  simp only [prod_biUnion hd, sum_biUnion hd, prod_map, sum_map, emb_apply,
    prod_const, card_range] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  simp only [sum_const, card_range, nsmul_eq_mul, summandTot]

private lemma bounded_identity_plus (N : ℕ) :
    (∏ i ∈ range N, factorPlus i) *
        (PowerSeries.mk fun n =>
          ∑ s ∈ multisetsWithSizeSum
            ((range N).biUnion fun i =>
              (range (i + 1)).map
                (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
                  ℕ ↪ ℕ × ℕ)).toList n,
            gSign s) =
      ∑ i ∈ range N, summandPlus i := by
  have emb_apply : ∀ (i a : ℕ),
      ((⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)) a =
        (i + 1, a + 1) :=
    fun i a => rfl
  have memP : ∀ {c : ℕ × ℕ},
      c ∈ ((range N).biUnion fun i =>
        (range (i + 1)).map
          (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)) ↔
        1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ N := by
    intro c
    rw [← mem_nColorPartsUpTo]
    simp [nColorPartsUpTo, emb_apply]
  have h := (finite_identity_signed
    ((range N).biUnion fun i =>
      (range (i + 1)).map
        (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ))
    fun p hp => by have := memP.mp hp; omega).2
  have hd : (range N : Set ℕ).PairwiseDisjoint fun i =>
      (range (i + 1)).map
        (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hi hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, _, he⟩ := Finset.mem_map.mp hj
    change (j + 1, b + 1) = (i + 1, a + 1) at he
    exact hij (by simpa using congrArg Prod.fst he.symm)
  simp only [prod_biUnion hd, sum_biUnion hd, prod_map, sum_map, emb_apply,
    prod_const, card_range] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  simp only [sum_const, card_range, nsmul_eq_mul, summandPlus]

private lemma summable_summandTot : Summable summandTot := by
  apply summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  have h : (n : ℕ∞) < ((i + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : n < i + 1)
  apply h.trans_le
  rw [summandTot, order_mul, order_mul, order_X_pow]
  exact le_self_add.trans le_add_self

private lemma summable_summandPlus : Summable summandPlus := by
  apply summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  have h : (n : ℕ∞) < ((i + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : n < i + 1)
  apply h.trans_le
  rw [summandPlus, termPlus, order_mul, order_mul, order_X_pow]
  exact le_self_add.trans le_add_self

private lemma multipliable_factor :
    Multipliable (fun i => (1 - X ^ (i + 1)) ^ (i + 1) : ℕ → ℚ⟦X⟧) := by
  have hpt : ∀ i, ((1 - X ^ (i + 1)) ^ (i + 1) : ℚ⟦X⟧)
      = 1 + ((1 - X ^ (i + 1)) ^ (i + 1) - 1) := fun i => by ring
  rw [funext hpt]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨g, hg⟩ := sub_one_dvd_pow_sub_one (1 - X ^ (i + 1) : ℚ⟦X⟧) (i + 1)
  change (n : ℕ∞) < ((1 - X ^ (i + 1) : ℚ⟦X⟧) ^ (i + 1) - 1).order
  rw [hg, show (1 - X ^ (i + 1) : ℚ⟦X⟧) - 1 = -X ^ (i + 1) by ring,
    order_mul, order_neg, order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : n < i + 1)) le_self_add

private lemma multipliable_factorPlus : Multipliable factorPlus := by
  have heq : factorPlus = fun i => 1 + (factorPlus i - 1) := by ext1 i; ring
  rw [heq]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨g, hg⟩ := sub_one_dvd_pow_sub_one (1 + X ^ (i + 1) : ℚ⟦X⟧) (i + 1)
  change (n : ℕ∞) < ((1 + X ^ (i + 1) : ℚ⟦X⟧) ^ (i + 1) - 1).order
  rw [hg, show (1 + X ^ (i + 1) : ℚ⟦X⟧) - 1 = X ^ (i + 1) by ring, order_mul, order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : n < i + 1)) le_self_add

/-- The odd and even totals add up to the total number of parts. -/
private lemma sum_odd_add_even (n : ℕ) :
    ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) +
      ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ) =
      ∑ s ∈ nColorPartitions n, totCount s := by
  have hE : (nColorPartitions n).filter (fun s => Even s.card) =
      (nColorPartitions n).filter (fun s => ¬Odd s.card) := by
    ext s
    simp only [Finset.mem_filter, Nat.not_odd_iff_even]
  rw [hE]
  simp only [totCount, ← Nat.cast_sum, ← Nat.cast_add]
  congr 1
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private lemma gSign_of_odd {s : Multiset (ℕ × ℕ)} (h : Odd s.card) : gSign s = s.card := by
  simp [gSign, h.neg_one_pow]

private lemma gSign_of_even {s : Multiset (ℕ × ℕ)} (h : Even s.card) :
    gSign s = -(s.card : ℚ) := by
  simp [gSign, h.neg_one_pow]

/-- The odd and even totals subtract to the signed part count. -/
private lemma sum_odd_sub_even (n : ℕ) :
    ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) -
      ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ) =
      ∑ s ∈ nColorPartitions n, gSign s := by
  have hE : (nColorPartitions n).filter (fun s => Even s.card) =
      (nColorPartitions n).filter (fun s => ¬Odd s.card) := by
    ext s
    simp only [Finset.mem_filter, Nat.not_odd_iff_even]
  have hsplit := Finset.sum_filter_add_sum_filter_not (nColorPartitions n)
    (fun s => Odd s.card) gSign
  have hodd : ∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), gSign s =
      ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun s hs => gSign_of_odd (Finset.mem_filter.mp hs).2
  have heven : ∑ s ∈ (nColorPartitions n).filter (fun s => ¬Odd s.card), gSign s =
      -((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ) := by
    rw [← hE, Nat.cast_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s hs => gSign_of_even (Finset.mem_filter.mp hs).2
  rw [sub_eq_add_neg, ← hodd, ← heven]
  exact hsplit

end nColor_totalParts_generatingFunction

open nColor_totalParts_generatingFunction Filter Finset PowerSeries.WithPiTopology
open scoped Topology

/-- **Generating functions for the total number of parts of $n$-color partitions.** For
$m \ge 0$ let $T_o(m)$ (resp. $T_e(m)$) be the total number of parts, counted with
multiplicity, over the $n$-color partitions of $m$ having an odd (resp. even) number of parts.
Then, as formal power series in $q$ with rational coefficients,
$$\sum_{m \ge 1} \frac{m q^m}{1 - q^m} =
\prod_{m \ge 1} (1 - q^m)^m \sum_{m \ge 0} \bigl(T_o(m) + T_e(m)\bigr) q^m$$
and
$$\sum_{m \ge 1} \frac{m q^m}{1 + q^m} =
\prod_{m \ge 1} (1 + q^m)^m \sum_{m \ge 0} \bigl(T_o(m) - T_e(m)\bigr) q^m.$$

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 3 (`integers-2025-A94-thm-3`). -/
public theorem nColor_totalParts_generatingFunction :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 - X ^ (m + 1))⁻¹ =
        (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) +
              ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)) ∧
      ∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 + X ^ (m + 1))⁻¹ =
        (∏' m : ℕ, (1 + X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) -
              ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)
    := by
  constructor
  · have marked : Tendsto
        (fun N => PowerSeries.mk fun n =>
          ∑ s ∈ multisetsWithSizeSum
            ((range N).biUnion fun i =>
              (range (i + 1)).map
                (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
                  ℕ ↪ ℕ × ℕ)).toList n,
            totCount s) atTop
        (𝓝 (PowerSeries.mk fun n => ∑ s ∈ nColorPartitions n, totCount s)) := by
      apply (tendsto_iff_coeff_tendsto ..).mpr
      intro n
      apply tendsto_atTop_of_eventually_const (i₀ := n)
      intro N hN
      have emb_apply : ∀ (i a : ℕ),
          ((⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)) a =
            (i + 1, a + 1) :=
        fun i a => rfl
      have memP : ∀ {c : ℕ × ℕ},
          c ∈ ((range N).biUnion fun i =>
            (range (i + 1)).map
              (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)) ↔
            1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ N := by
        intro c
        rw [← mem_nColorPartsUpTo]
        simp [nColorPartsUpTo, emb_apply]
      have hPAL : ∀ p ∈ ((range N).biUnion fun i =>
          (range (i + 1)).map
            (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
              ℕ ↪ ℕ × ℕ)).toList, 1 ≤ p.1 := by
        intro p hp
        have h := memP.mp (Finset.mem_toList.mp hp)
        omega
      have memB : ∀ (s : Multiset (ℕ × ℕ)),
          s ∈ multisetsWithSizeSum
              ((range N).biUnion fun i =>
                (range (i + 1)).map
                  (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
                    ℕ ↪ ℕ × ℕ)).toList n ↔
            (∀ d ∈ s,
              d ∈ ((range N).biUnion fun i =>
                (range (i + 1)).map
                  (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
                    ℕ ↪ ℕ × ℕ))) ∧
              (s.map Prod.fst).sum = n := by
        intro s
        rw [mem_multisetsWithSizeSum _ hPAL n s]
        simp only [Finset.mem_toList]
      -- Every part has size at most the total, so colors above that bound have no effect.
      have stab : multisetsWithSizeSum
          ((range N).biUnion fun i =>
            (range (i + 1)).map
              (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)).toList
          n = nColorPartitions n := by
        ext s
        rw [memB, mem_nColorPartitions]
        simp only [memP]
        constructor
        · rintro ⟨hall, hsum⟩
          exact ⟨fun p hp => ⟨(hall p hp).1, (hall p hp).2.1⟩, hsum⟩
        · rintro ⟨hall, hsum⟩
          refine ⟨fun p hp => ⟨(hall p hp).1, (hall p hp).2, ?_⟩, hsum⟩
          exact (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)).trans
            (hsum.le.trans hN)
      simp only [coeff_mk, stab]
    have limit := multipliable_factor.tendsto_prod_tprod_nat.mul marked
    have sums := summable_summandTot.hasSum.tendsto_sum_nat
    have heq := tendsto_nhds_unique sums (limit.congr fun N => bounded_identity_total N)
    simpa [summandTot, mul_assoc, ← sum_odd_add_even] using heq
  · have marked : Tendsto
        (fun N => PowerSeries.mk fun n =>
          ∑ s ∈ multisetsWithSizeSum
            ((range N).biUnion fun i =>
              (range (i + 1)).map
                (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
                  ℕ ↪ ℕ × ℕ)).toList n,
            gSign s) atTop
        (𝓝 (PowerSeries.mk fun n => ∑ s ∈ nColorPartitions n, gSign s)) := by
      apply (tendsto_iff_coeff_tendsto ..).mpr
      intro n
      apply tendsto_atTop_of_eventually_const (i₀ := n)
      intro N hN
      have emb_apply : ∀ (i a : ℕ),
          ((⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)) a =
            (i + 1, a + 1) :=
        fun i a => rfl
      have memP : ∀ {c : ℕ × ℕ},
          c ∈ ((range N).biUnion fun i =>
            (range (i + 1)).map
              (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)) ↔
            1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ N := by
        intro c
        rw [← mem_nColorPartsUpTo]
        simp [nColorPartsUpTo, emb_apply]
      have hPAL : ∀ p ∈ ((range N).biUnion fun i =>
          (range (i + 1)).map
            (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
              ℕ ↪ ℕ × ℕ)).toList, 1 ≤ p.1 := by
        intro p hp
        have h := memP.mp (Finset.mem_toList.mp hp)
        omega
      have memB : ∀ (s : Multiset (ℕ × ℕ)),
          s ∈ multisetsWithSizeSum
              ((range N).biUnion fun i =>
                (range (i + 1)).map
                  (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
                    ℕ ↪ ℕ × ℕ)).toList n ↔
            (∀ d ∈ s,
              d ∈ ((range N).biUnion fun i =>
                (range (i + 1)).map
                  (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ :
                    ℕ ↪ ℕ × ℕ))) ∧
              (s.map Prod.fst).sum = n := by
        intro s
        rw [mem_multisetsWithSizeSum _ hPAL n s]
        simp only [Finset.mem_toList]
      -- Every part has size at most the total, so colors above that bound have no effect.
      have stab : multisetsWithSizeSum
          ((range N).biUnion fun i =>
            (range (i + 1)).map
              (⟨fun j => (i + 1, j + 1), fun _ _ h => by simpa using h⟩ : ℕ ↪ ℕ × ℕ)).toList
          n = nColorPartitions n := by
        ext s
        rw [memB, mem_nColorPartitions]
        simp only [memP]
        constructor
        · rintro ⟨hall, hsum⟩
          exact ⟨fun p hp => ⟨(hall p hp).1, (hall p hp).2.1⟩, hsum⟩
        · rintro ⟨hall, hsum⟩
          refine ⟨fun p hp => ⟨(hall p hp).1, (hall p hp).2, ?_⟩, hsum⟩
          exact (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)).trans
            (hsum.le.trans hN)
      simp only [coeff_mk, stab]
    have limit := multipliable_factorPlus.tendsto_prod_tprod_nat.mul marked
    have sums := summable_summandPlus.hasSum.tendsto_sum_nat
    have heq := tendsto_nhds_unique sums (limit.congr fun N => bounded_identity_plus N)
    simpa [summandPlus, factorPlus, termPlus, mul_assoc, ← sum_odd_sub_even] using heq

end MetaMathlibExt
