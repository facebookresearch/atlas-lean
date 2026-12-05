/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Divisor sum via distinct n-color partitions

For `m ≥ 1`, the divisor sum `σ(m)` equals the convolution of the signed
odd-minus-even distinct-parts totals with the number of `n`-color partitions.
We rewrite the difference as a signed sum over distinct partitions, split it
over the marked part, and reindex by moving the unmarked rest next to the
ordinary partition. The inner alternating sum over sub-multisets vanishes
unless the rest uses a single colored part, in which case that part's size
divides `m`; summing the divisor indicator over the palette gives `σ(m)`.
The paper uses generating functions; we give a finite counting proof.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Corollary 8.
-/

namespace MetaMathlibExt

open Finset

/-- Palette of colored parts of size at most `m`, as a finset. -/
private def palette (m : ℕ) : Finset (ℕ × ℕ) := (nColorPartsUpTo m).toFinset

private theorem mem_palette {m : ℕ} {p : ℕ × ℕ} :
    p ∈ palette m ↔ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ m := by
  simp only [palette, List.mem_toFinset, mem_nColorPartsUpTo]

/-- The odd-minus-even distinct-parts difference as a signed sum over distinct partitions. -/
private theorem diff_eq_sum_neg_one_pow (k : ℕ) :
    ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℤ) -
      ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℤ) =
      ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
        (-1 : ℤ) ^ (s.card + 1) * (s.card : ℤ) := by
  rw [← filter_filter (fun s : Multiset (ℕ × ℕ) => s.Nodup) (fun s => Odd s.card),
    ← filter_filter (fun s : Multiset (ℕ × ℕ) => s.Nodup) (fun s => Even s.card)]
  have hsplit := sum_filter_add_sum_filter_not
    ((nColorPartitions k).filter fun s : Multiset (ℕ × ℕ) => s.Nodup)
    (fun s => Odd s.card) (fun s => (-1 : ℤ) ^ (s.card + 1) * (s.card : ℤ))
  have hA : ∑ s ∈ ((nColorPartitions k).filter fun s : Multiset (ℕ × ℕ) => s.Nodup).filter
      (fun s => Odd s.card), (-1 : ℤ) ^ (s.card + 1) * (s.card : ℤ) =
      ((∑ s ∈ ((nColorPartitions k).filter fun s : Multiset (ℕ × ℕ) => s.Nodup).filter
        (fun s => Odd s.card), s.card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun s hs => ?_
    have hs : Odd s.card := (mem_filter.mp hs).2
    have he : Even (s.card + 1) := hs.add_one
    rw [he.neg_one_pow, one_mul]
  have hEvenEq : ((nColorPartitions k).filter fun s : Multiset (ℕ × ℕ) => s.Nodup).filter
      (fun s => ¬Odd s.card) =
      ((nColorPartitions k).filter fun s : Multiset (ℕ × ℕ) => s.Nodup).filter
        (fun s => Even s.card) :=
    filter_congr fun s _ => Nat.not_odd_iff_even
  have hB : ∑ s ∈ ((nColorPartitions k).filter fun s : Multiset (ℕ × ℕ) => s.Nodup).filter
      (fun s => ¬Odd s.card), (-1 : ℤ) ^ (s.card + 1) * (s.card : ℤ) =
      -((∑ s ∈ ((nColorPartitions k).filter fun s : Multiset (ℕ × ℕ) => s.Nodup).filter
        (fun s => Even s.card), s.card : ℕ) : ℤ) := by
    rw [hEvenEq, Nat.cast_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hs : Even s.card := (mem_filter.mp hs).2
    have ho : Odd (s.card + 1) := hs.add_one
    rw [ho.neg_one_pow]
    ring
  rw [← hsplit, hA, hB]
  ring

/-- A signed part-count splits as a sum over the distinct parts. -/
private theorem neg_one_pow_mul_card_eq_sum_toFinset {s : Multiset (ℕ × ℕ)}
    (hnd : s.Nodup) :
    (-1 : ℤ) ^ (s.card + 1) * (s.card : ℤ) =
      ∑ _p ∈ s.toFinset, (-1 : ℤ) ^ (s.card + 1) := by
  rw [sum_const, Multiset.toFinset_card_of_nodup hnd, nsmul_eq_mul, mul_comm]

/-- Each convolution term is a sum over marked pairs of partitions. -/
private theorem term_eq_triple_sum {m k : ℕ} :
    (((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℤ) -
        ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) :
          ℤ)) *
      (nColorPartitions (m - k)).card =
    ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
      ∑ _p ∈ s.toFinset, ∑ _t ∈ nColorPartitions (m - k), (-1 : ℤ) ^ (s.card + 1) := by
  rw [diff_eq_sum_neg_one_pow, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨_, hnd⟩ := mem_filter.mp hs
  rw [neg_one_pow_mul_card_eq_sum_toFinset hnd, sum_mul, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp

/-- Size-sums split over sums of multisets. -/
private theorem map_fst_sum_add (s t : Multiset (ℕ × ℕ)) :
    ((s + t).map Prod.fst).sum = (s.map Prod.fst).sum + (t.map Prod.fst).sum := by
  simp

/-- Size-sums split over differences of multisets. -/
private theorem map_fst_sum_sub_add_cancel {s t : Multiset (ℕ × ℕ)} (h : t ≤ s) :
    ((s - t).map Prod.fst).sum + (t.map Prod.fst).sum = (s.map Prod.fst).sum := by
  rw [← map_fst_sum_add, Multiset.sub_add_cancel h]

private theorem nodup_sub_singleton {s : Multiset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hnd : s.Nodup) : (s - {p}).Nodup :=
  Multiset.nodup_of_le (Multiset.sub_le_self _ _) hnd

private theorem not_mem_sub_singleton_of_nodup {s : Multiset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hnd : s.Nodup) (hp : p ∈ s) : p ∉ s - {p} := by
  have h1 : s.count p = 1 := by
    have hle := (Multiset.nodup_iff_count_le_one.mp hnd) p
    have hpos := Multiset.count_pos.mpr hp
    omega
  have h2 : (s - {p}).count p = 0 := by
    rw [Multiset.sub_singleton, Multiset.count_erase_self, h1]
  intro h
  have hpos := Multiset.count_pos.mpr h
  omega

private theorem card_sub_singleton_of_mem {s : Multiset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ s) : (s - {p}).card + 1 = s.card := by
  have h := congrArg Multiset.card
    (Multiset.sub_add_cancel (Multiset.singleton_le.mpr hp))
  simpa using h

private theorem val_le_of_subset_toFinset {X : Finset (ℕ × ℕ)} {u : Multiset (ℕ × ℕ)}
    (h : X ⊆ u.toFinset) : X.val ≤ u := by
  rw [Finset.val_le_iff_val_subset]
  intro x hx
  exact Multiset.mem_toFinset.mp (h (Finset.mem_val.mp hx))

private theorem nodup_add_singleton_of_not_mem {X : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∉ X.val) : (X.val + {p}).Nodup :=
  Multiset.nodup_add.mpr ⟨X.2, Multiset.nodup_singleton p,
    Multiset.disjoint_singleton.mpr hp⟩

/-- Marked pairs of partitions, indexed by total, distinct part, mark and rest. -/
private def Jidx (m : ℕ) :
    Finset (Σ _ : ℕ, Σ _ : Multiset (ℕ × ℕ), Σ _ : ℕ × ℕ, Multiset (ℕ × ℕ)) :=
  (Icc 1 m).sigma fun k =>
    ((nColorPartitions k).filter fun s => s.Nodup).sigma fun s =>
      s.toFinset.sigma fun _ => nColorPartitions (m - k)

/-- Marked parts with the combined rest, indexed by mark, rest and kept parts. -/
private def Kidx (m : ℕ) :
    Finset (Σ _ : ℕ × ℕ, Σ _ : Multiset (ℕ × ℕ), Finset (ℕ × ℕ)) :=
  (palette m).sigma fun p =>
    (nColorPartitions (m - p.1)).sigma fun u => (u.toFinset \ {p}).powerset

private def fwd :
    (Σ _ : ℕ, Σ _ : Multiset (ℕ × ℕ), Σ _ : ℕ × ℕ, Multiset (ℕ × ℕ)) →
    (Σ _ : ℕ × ℕ, Σ _ : Multiset (ℕ × ℕ), Finset (ℕ × ℕ)) :=
  fun x => ⟨x.2.2.1, (x.2.1 - {x.2.2.1}) + x.2.2.2, (x.2.1 - {x.2.2.1}).toFinset⟩

private def bwd :
    (Σ _ : ℕ × ℕ, Σ _ : Multiset (ℕ × ℕ), Finset (ℕ × ℕ)) →
    (Σ _ : ℕ, Σ _ : Multiset (ℕ × ℕ), Σ _ : ℕ × ℕ, Multiset (ℕ × ℕ)) :=
  fun y => ⟨(y.2.2.val.map Prod.fst).sum + y.1.1, y.2.2.val + {y.1}, y.1,
    y.2.1 - y.2.2.val⟩

private def wJ :
    (Σ _ : ℕ, Σ _ : Multiset (ℕ × ℕ), Σ _ : ℕ × ℕ, Multiset (ℕ × ℕ)) → ℤ :=
  fun x => (-1 : ℤ) ^ (x.2.1.card + 1)

private def wK :
    (Σ _ : ℕ × ℕ, Σ _ : Multiset (ℕ × ℕ), Finset (ℕ × ℕ)) → ℤ :=
  fun y => (-1 : ℤ) ^ (y.2.2.card)

private theorem mem_Jidx {m k : ℕ} {s t : Multiset (ℕ × ℕ)} {p : ℕ × ℕ} :
    (⟨k, s, p, t⟩ :
      Σ _ : ℕ, Σ _ : Multiset (ℕ × ℕ), Σ _ : ℕ × ℕ, Multiset (ℕ × ℕ)) ∈ Jidx m ↔
    k ∈ Icc 1 m ∧ s ∈ (nColorPartitions k).filter (fun s => s.Nodup) ∧
      p ∈ s.toFinset ∧ t ∈ nColorPartitions (m - k) := by
  constructor
  · intro h
    unfold Jidx at h
    exact ⟨(mem_sigma.mp h).1, (mem_sigma.mp (mem_sigma.mp h).2).1,
      (mem_sigma.mp (mem_sigma.mp (mem_sigma.mp h).2).2).1,
      (mem_sigma.mp (mem_sigma.mp (mem_sigma.mp h).2).2).2⟩
  · rintro ⟨hk, hs, hp, ht⟩
    unfold Jidx
    exact mem_sigma.mpr ⟨hk, mem_sigma.mpr ⟨hs, mem_sigma.mpr ⟨hp, ht⟩⟩⟩

private theorem mem_Kidx {m : ℕ} {p : ℕ × ℕ} {u : Multiset (ℕ × ℕ)}
    {X : Finset (ℕ × ℕ)} :
    (⟨p, u, X⟩ : Σ _ : ℕ × ℕ, Σ _ : Multiset (ℕ × ℕ), Finset (ℕ × ℕ)) ∈ Kidx m ↔
    p ∈ palette m ∧ u ∈ nColorPartitions (m - p.1) ∧
      X ∈ (u.toFinset \ {p}).powerset := by
  constructor
  · intro h
    unfold Kidx at h
    exact ⟨(mem_sigma.mp h).1, (mem_sigma.mp (mem_sigma.mp h).2).1,
      (mem_sigma.mp (mem_sigma.mp h).2).2⟩
  · rintro ⟨hp, hu, hX⟩
    unfold Kidx
    exact mem_sigma.mpr ⟨hp, mem_sigma.mpr ⟨hu, hX⟩⟩

/-- Moving the marked part's complement to the rest is a weight-preserving bijection. -/
private theorem sum_Jidx_eq_sum_Kidx (m : ℕ) :
    ∑ x ∈ Jidx m, wJ x = ∑ y ∈ Kidx m, wK y := by
  refine sum_nbij' fwd bwd ?hi ?hj ?li ?ri ?hw
  · rintro ⟨k, s, p, t⟩ hx
    obtain ⟨hk, hs, hp, ht⟩ := mem_Jidx.mp hx
    have hps : p ∈ s := Multiset.mem_toFinset.mp hp
    have hnd : s.Nodup := (mem_filter.mp hs).2
    obtain ⟨hcol, hwt⟩ := (mem_nColorPartitions k s).mp (mem_filter.mp hs).1
    have hple : p.1 ≤ k := by
      have hmem : p.1 ∈ s.map Prod.fst := Multiset.mem_map_of_mem Prod.fst hps
      have hle := Multiset.le_sum_of_mem hmem
      omega
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    change (⟨p, (s - {p}) + t, (s - {p}).toFinset⟩ :
      Σ _ : ℕ × ℕ, Σ _ : Multiset (ℕ × ℕ), Finset (ℕ × ℕ)) ∈ Kidx m
    rw [mem_Kidx]
    refine ⟨?hp_mem, ?hu_mem, ?hX_mem⟩
    · rw [mem_palette]
      exact ⟨(hcol p hps).1, (hcol p hps).2, hple.trans hkm⟩
    · have htW := (mem_nColorPartitions (m - k) t).mp ht
      have hsub : ((s - {p}).map Prod.fst).sum = k - p.1 := by
        have h := map_fst_sum_sub_add_cancel (Multiset.singleton_le.mpr hps)
        rw [hwt] at h
        simp only [Multiset.map_singleton, Multiset.sum_singleton] at h
        omega
      refine (mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact hcol x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
        · exact htW.1 x hx
      · rw [map_fst_sum_add, hsub, htW.2]
        omega
    · rw [mem_powerset]
      intro x hx
      have hxs : x ∈ s - {p} := Multiset.mem_toFinset.mp hx
      refine mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inl hxs)), ?_⟩
      simp only [mem_singleton]
      intro hxeq
      subst hxeq
      exact (not_mem_sub_singleton_of_nodup hnd hps) hxs
  · rintro ⟨p, u, X⟩ hy
    obtain ⟨hpP, hu, hX⟩ := mem_Kidx.mp hy
    have hpal := mem_palette.mp hpP
    obtain ⟨hcolu, hwtu⟩ := (mem_nColorPartitions (m - p.1) u).mp hu
    have hXsub : X ⊆ u.toFinset \ {p} := mem_powerset.mp hX
    have hXsub' : X ⊆ u.toFinset := fun x hx => (mem_sdiff.mp (hXsub hx)).1
    have hXle : X.val ≤ u := val_le_of_subset_toFinset hXsub'
    have hpX : p ∉ X := fun h => (mem_sdiff.mp (hXsub h)).2 (mem_singleton_self p)
    have hpXval : p ∉ X.val := fun h => hpX (Finset.mem_val.mp h)
    have h1j : 1 ≤ p.1 := hpal.1.trans hpal.2.1
    have hjm : p.1 ≤ m := hpal.2.2
    obtain ⟨v, huv⟩ := Multiset.le_iff_exists_add.mp hXle
    have hwt_le : (X.val.map Prod.fst).sum ≤ (u.map Prod.fst).sum := by
      rw [huv, map_fst_sum_add]
      exact Nat.le_add_right _ _
    have hnd_s : (X.val + {p}).Nodup := nodup_add_singleton_of_not_mem hpXval
    change (⟨(X.val.map Prod.fst).sum + p.1, X.val + {p}, p, u - X.val⟩ :
      Σ _ : ℕ, Σ _ : Multiset (ℕ × ℕ), Σ _ : ℕ × ℕ, Multiset (ℕ × ℕ)) ∈ Jidx m
    rw [mem_Jidx]
    refine ⟨?hk, ?hs, ?hp, ?ht⟩
    · rw [mem_Icc]
      constructor <;> omega
    · refine mem_filter.mpr ⟨(mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩, hnd_s⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · have hxX : x ∈ X := Finset.mem_val.mp hx
          have hxu : x ∈ u := Multiset.mem_toFinset.mp (hXsub' hxX)
          exact hcolu x hxu
        · rw [Multiset.mem_singleton.mp hx]
          exact ⟨hpal.1, hpal.2.1⟩
      · rw [map_fst_sum_add]
        simp only [Multiset.map_singleton, Multiset.sum_singleton]
    · exact Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self p)))
    · have hsub : ((u - X.val).map Prod.fst).sum + (X.val.map Prod.fst).sum =
          (u.map Prod.fst).sum :=
        map_fst_sum_sub_add_cancel hXle
      refine (mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩
      · intro x hx
        exact hcolu x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
      · omega
  · rintro ⟨k, s, p, t⟩ hx
    obtain ⟨_, hs, hp, _⟩ := mem_Jidx.mp hx
    have hps : p ∈ s := Multiset.mem_toFinset.mp hp
    have hnd : s.Nodup := (mem_filter.mp hs).2
    obtain ⟨_, hwt⟩ := (mem_nColorPartitions k s).mp (mem_filter.mp hs).1
    have hple : p.1 ≤ k := by
      have hmem : p.1 ∈ s.map Prod.fst := Multiset.mem_map_of_mem Prod.fst hps
      have hle := Multiset.le_sum_of_mem hmem
      omega
    have hnd_sub : (s - {p}).Nodup := nodup_sub_singleton hnd
    have hval : (s - {p}).toFinset.val = s - {p} := by
      show (s - {p}).toFinset.1 = s - {p}
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd_sub]
    have hsub_wt : ((s - {p}).map Prod.fst).sum = k - p.1 := by
      have h := map_fst_sum_sub_add_cancel (Multiset.singleton_le.mpr hps)
      rw [hwt] at h
      simp only [Multiset.map_singleton, Multiset.sum_singleton] at h
      omega
    have hSadd : s - {p} + {p} = s :=
      Multiset.sub_add_cancel (Multiset.singleton_le.mpr hps)
    change (⟨((s - {p}).toFinset.val.map Prod.fst).sum + p.1,
        (s - {p}).toFinset.val + {p}, p,
        ((s - {p}) + t) - (s - {p}).toFinset.val⟩ :
      Σ _ : ℕ, Σ _ : Multiset (ℕ × ℕ), Σ _ : ℕ × ℕ, Multiset (ℕ × ℕ)) = ⟨k, s, p, t⟩
    rw [hval]
    have hkk : ((s - {p}).map Prod.fst).sum + p.1 = k := by omega
    have htt : (s - {p}) + t - (s - {p}) = t := by
      rw [add_comm (s - {p}) t, Multiset.add_sub_cancel_right]
    rw [hkk, hSadd, htt]
  · rintro ⟨p, u, X⟩ hy
    obtain ⟨_, _, hX⟩ := mem_Kidx.mp hy
    have hXsub : X ⊆ u.toFinset \ {p} := mem_powerset.mp hX
    have hXsub' : X ⊆ u.toFinset := fun x hx => (mem_sdiff.mp (hXsub hx)).1
    have hXle : X.val ≤ u := val_le_of_subset_toFinset hXsub'
    have hs'p : (X.val + {p}) - {p} = X.val := Multiset.add_sub_cancel_right
    have hu' : X.val + (u - X.val) = u := by
      rw [add_comm, Multiset.sub_add_cancel hXle]
    change (⟨p, ((X.val + {p}) - {p}) + (u - X.val),
        ((X.val + {p}) - {p}).toFinset⟩ :
      Σ _ : ℕ × ℕ, Σ _ : Multiset (ℕ × ℕ), Finset (ℕ × ℕ)) = ⟨p, u, X⟩
    rw [hs'p, hu', Finset.val_toFinset]
  · rintro ⟨_, s, p, _⟩ hx
    obtain ⟨_, hs, hp, _⟩ := mem_Jidx.mp hx
    have hps : p ∈ s := Multiset.mem_toFinset.mp hp
    have hnd : s.Nodup := (mem_filter.mp hs).2
    have hnd_sub : (s - {p}).Nodup := nodup_sub_singleton hnd
    have hcard : s.card = (s - {p}).card + 1 :=
      (card_sub_singleton_of_mem hps).symm
    have htf : ((s - {p}).toFinset).card = (s - {p}).card :=
      Multiset.toFinset_card_of_nodup hnd_sub
    change (-1 : ℤ) ^ (s.card + 1) = (-1 : ℤ) ^ (((s - {p}).toFinset).card)
    rw [hcard, htf]
    have h2 : ∀ c : ℕ, (-1 : ℤ) ^ ((c + 1) + 1) = (-1 : ℤ) ^ c := by
      intro c
      have hc2 : (c + 1) + 1 = c + 2 := by ring
      rw [hc2, pow_add]
      norm_num
    exact h2 _

/-- An alternating sum over a powerset detects whether the set is empty. -/
private theorem sum_powerset_neg_one_pow (T : Finset (ℕ × ℕ)) :
    ∑ X ∈ T.powerset, (-1 : ℤ) ^ X.card = (if T = ∅ then 1 else 0) := by
  by_cases hT : T = ∅
  · subst hT
    simp
  · rw [ite_eq_right hT]
    have h := prod_add (fun _ : ℕ × ℕ => (-1 : ℤ)) (fun _ => (1 : ℤ)) T
    simp only [neg_add_cancel, prod_const, mul_one, one_pow] at h
    have hcard : T.card ≠ 0 := fun hc => hT (card_eq_zero.mp hc)
    rw [zero_pow hcard] at h
    exact h.symm

/-- Partitions using only copies of one part are counted by divisibility. -/
private theorem card_all_single_part {m : ℕ} {p : ℕ × ℕ}
    (hc : 1 ≤ p.2 ∧ p.2 ≤ p.1) (hjm : p.1 ≤ m) :
    ((nColorPartitions (m - p.1)).filter fun u => u.toFinset \ {p} = ∅).card =
      (if p.1 ∣ m then 1 else 0) := by
  have h1j : 1 ≤ p.1 := hc.1.trans hc.2
  have hsub : ∀ u : Multiset (ℕ × ℕ),
      u.toFinset \ {p} = ∅ ↔ ∀ q ∈ u, q = p := by
    intro u
    rw [sdiff_eq_empty_iff_subset, subset_singleton_iff']
    constructor
    · intro h q hq
      exact h q (Multiset.mem_toFinset.mpr hq)
    · intro h q hq
      exact h q (Multiset.mem_toFinset.mp hq)
  have hwt : ∀ u : Multiset (ℕ × ℕ), (∀ q ∈ u, q = p) →
      u ∈ nColorPartitions (m - p.1) → u.card * p.1 = m - p.1 := by
    intro u hall huP
    obtain ⟨-, huw⟩ := (mem_nColorPartitions _ u).mp huP
    have hueq : u = Multiset.replicate u.card p := Multiset.eq_replicate_of_mem hall
    have h := congrArg (fun s : Multiset (ℕ × ℕ) => (s.map Prod.fst).sum) hueq
    simp only [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul] at h
    omega
  by_cases hdvd : p.1 ∣ m
  · rw [ite_eq_left hdvd]
    have hrj : (m - p.1) / p.1 * p.1 = m - p.1 :=
      Nat.div_mul_cancel (Nat.dvd_sub hdvd dvd_rfl)
    have hexP : Multiset.replicate ((m - p.1) / p.1) p ∈ nColorPartitions (m - p.1) := by
      refine (mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩
      · intro q hq
        rw [Multiset.eq_of_mem_replicate hq]
        exact hc
      · simp only [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
        exact hrj
    have hexE : (Multiset.replicate ((m - p.1) / p.1) p).toFinset \ {p} = ∅ := by
      rw [sdiff_eq_empty_iff_subset]
      intro x hx
      have hx' : x ∈ Multiset.replicate ((m - p.1) / p.1) p :=
        Multiset.mem_toFinset.mp hx
      rw [Multiset.eq_of_mem_replicate hx']
      exact mem_singleton_self p
    have huniq : ∀ u ∈ (nColorPartitions (m - p.1)).filter
        (fun u => u.toFinset \ {p} = ∅),
        u = Multiset.replicate ((m - p.1) / p.1) p := by
      intro u hu
      obtain ⟨huP, huE⟩ := mem_filter.mp hu
      have hall : ∀ q ∈ u, q = p := (hsub u).mp huE
      have hcard : u.card = (m - p.1) / p.1 := by
        have heq : u.card * p.1 = (m - p.1) / p.1 * p.1 :=
          (hwt u hall huP).trans hrj.symm
        exact mul_right_cancel₀ (ne_of_gt h1j) heq
      have hueq : u = Multiset.replicate u.card p := Multiset.eq_replicate_of_mem hall
      rw [hcard] at hueq
      exact hueq
    have hset : (nColorPartitions (m - p.1)).filter (fun u => u.toFinset \ {p} = ∅) =
        {Multiset.replicate ((m - p.1) / p.1) p} := by
      ext u
      simp only [mem_filter, mem_singleton]
      constructor
      · intro hu
        exact huniq u (mem_filter.mpr hu)
      · intro hu
        subst hu
        exact ⟨hexP, hexE⟩
    rw [hset, card_singleton]
  · rw [ite_eq_right hdvd, card_eq_zero, eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨huP, huE⟩ := mem_filter.mp hu
    have hall : ∀ q ∈ u, q = p := (hsub u).mp huE
    have hdvd' : p.1 ∣ m - p.1 := ⟨u.card, by rw [mul_comm p.1]; exact (hwt u hall huP).symm⟩
    have hcon : p.1 ∣ m := by
      have h := Nat.dvd_add hdvd' dvd_rfl
      rwa [Nat.sub_add_cancel hjm] at h
    exact hdvd hcon

/-- The combined-rest sum collapses to a divisor indicator over the palette. -/
private theorem sum_Kidx_eq_sum_divisors (m : ℕ) :
    ∑ y ∈ Kidx m, wK y =
      ∑ p ∈ palette m, (if p.1 ∣ m then (1 : ℤ) else 0) := by
  unfold Kidx
  rw [sum_sigma]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_sigma]
  trans ∑ u ∈ nColorPartitions (m - p.1),
    (if u.toFinset \ {p} = ∅ then (1 : ℤ) else 0)
  · refine sum_congr rfl fun u _ => ?_
    exact sum_powerset_neg_one_pow (u.toFinset \ {p})
  · have hpal := mem_palette.mp hp
    have h := card_all_single_part (m := m) (p := p) ⟨hpal.1, hpal.2.1⟩ hpal.2.2
    rw [sum_boole]
    change (((nColorPartitions (m - p.1)).filter
      (fun u => u.toFinset \ {p} = ∅)).card : ℤ) = _
    rw [h]
    split_ifs with hdvd <;> simp

/-- The palette divisor-indicator sum is the divisor sum. -/
private theorem sum_palette_eq_sigma (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ palette m, (if p.1 ∣ m then (1 : ℤ) else 0) =
      (ArithmeticFunction.sigma 1 m : ℤ) := by
  have hbij : (∑ p ∈ palette m, (if p.1 ∣ m then (1 : ℤ) else 0)) =
      ∑ q ∈ (Icc 1 m).sigma (fun j => Icc 1 j), (if q.1 ∣ m then (1 : ℤ) else 0) := by
    refine sum_nbij' (fun p : ℕ × ℕ => (⟨p.1, p.2⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ => (q.1, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hc1, hc2, hjm⟩ := mem_palette.mp hp
      rw [mem_sigma]
      exact ⟨mem_Icc.mpr ⟨hc1.trans hc2, hjm⟩, mem_Icc.mpr ⟨hc1, hc2⟩⟩
    · intro q hq
      obtain ⟨hj, hc⟩ := mem_sigma.mp hq
      obtain ⟨-, hjm⟩ := mem_Icc.mp hj
      obtain ⟨hc1, hc2⟩ := mem_Icc.mp hc
      rw [mem_palette]
      exact ⟨hc1, hc2, hjm⟩
    · intro p _
      rfl
    · intro q _
      rfl
    · intro p _
      rfl
  rw [hbij]
  trans ∑ j ∈ Icc 1 m, ∑ _c ∈ Icc 1 j, (if j ∣ m then (1 : ℤ) else 0)
  · exact (sum_sigma' _ _ (fun j _ => (if j ∣ m then (1 : ℤ) else 0))).symm
  · have hinner : ∀ j ∈ Icc 1 m,
        (∑ _c ∈ Icc 1 j, (if j ∣ m then (1 : ℤ) else 0)) =
          (j : ℤ) * (if j ∣ m then 1 else 0) := by
      intro j _
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    trans ∑ j ∈ Icc 1 m, (j : ℤ) * (if j ∣ m then 1 else 0)
    · exact sum_congr rfl hinner
    · have hpt : ∀ j : ℕ, (j : ℤ) * (if j ∣ m then 1 else 0) =
          (if j ∣ m then (j : ℤ) else 0) := by
        intro j
        split_ifs with hj <;> simp
      trans ∑ j ∈ (Icc 1 m).filter (· ∣ m), (j : ℤ)
      · rw [sum_filter]
        exact sum_congr rfl fun j _ => hpt j
      · have hdiv : (Icc 1 m).filter (· ∣ m) = m.divisors := by
          ext d
          simp only [mem_filter, mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨-, -⟩, hdvd⟩
            exact ⟨hdvd, ne_of_gt hm⟩
          · rintro ⟨hdvd, hm0⟩
            have hmem : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨hdvd, hm0⟩
            exact ⟨⟨Nat.pos_of_mem_divisors hmem, Nat.divisor_le hmem⟩, hdvd⟩
        rw [hdiv, ← Nat.cast_sum]
        congr 1
        rw [ArithmeticFunction.sigma_apply]
        simp [pow_one]

/-- The marked-part sum flattens to the `Jidx` sum. -/
private theorem hflat_Jidx (m : ℕ) :
    (∑ k ∈ Icc 1 m, ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
      ∑ _p ∈ s.toFinset, ∑ _t ∈ nColorPartitions (m - k), (-1 : ℤ) ^ (s.card + 1)) =
      ∑ x ∈ Jidx m, wJ x := by
  have e1 : ∀ k : ℕ, ∀ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
      (∑ _p ∈ s.toFinset, ∑ _t ∈ nColorPartitions (m - k), (-1 : ℤ) ^ (s.card + 1)) =
        ∑ y ∈ s.toFinset.sigma (fun _ => nColorPartitions (m - k)),
          (-1 : ℤ) ^ (s.card + 1) := by
    intro k s _
    exact sum_sigma' _ _ _
  trans ∑ k ∈ Icc 1 m, ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
    ∑ y ∈ s.toFinset.sigma (fun _ => nColorPartitions (m - k)), (-1 : ℤ) ^ (s.card + 1)
  · exact sum_congr rfl fun k _ => sum_congr rfl fun s hs => e1 k s hs
  · have e2 : ∀ k : ℕ, (∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
        ∑ y ∈ s.toFinset.sigma (fun _ => nColorPartitions (m - k)),
          (-1 : ℤ) ^ (s.card + 1)) =
        ∑ z ∈ ((nColorPartitions k).filter fun s => s.Nodup).sigma
          (fun s => s.toFinset.sigma fun _ => nColorPartitions (m - k)),
          (-1 : ℤ) ^ (z.1.card + 1) := by
      intro k
      exact sum_sigma' _ _ _
    trans ∑ k ∈ Icc 1 m, ∑ z ∈ ((nColorPartitions k).filter fun s => s.Nodup).sigma
      (fun s => s.toFinset.sigma fun _ => nColorPartitions (m - k)),
      (-1 : ℤ) ^ (z.1.card + 1)
    · exact sum_congr rfl fun k _ => e2 k
    · exact sum_sigma' _ _ _

/-- **Divisor sum via distinct $n$-color partitions.** For $r \ge 0$ let $C(r)$ be the number
of $n$-color partitions of $r$, and let $C_o(D, r)$ (resp. $C_e(D, r)$) be the total number of
parts over the $n$-color partitions of $r$ into an odd (resp. even) number of distinct colored
parts. Then for every $m \ge 1$,
$$\sigma(m) = \sum_{k=1}^{m} \bigl(C_o(D, k) - C_e(D, k)\bigr)\, C(m-k),$$
where $\sigma(m)$ is the sum of the divisors of $m$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 8 (`integers-2025-A94-cor-8`). -/
public theorem sigma_eq_sum_nColor_distinctPartsDiff (m : ℕ) (hm : 1 ≤ m) :
    (ArithmeticFunction.sigma 1 m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℤ) -
            ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) :
              ℤ)) *
          (nColorPartitions (m - k)).card
    := by
  symm
  trans ∑ x ∈ Jidx m, wJ x
  · trans ∑ k ∈ Icc 1 m, ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
      ∑ _p ∈ s.toFinset, ∑ _t ∈ nColorPartitions (m - k), (-1 : ℤ) ^ (s.card + 1)
    · exact sum_congr rfl fun k _ => term_eq_triple_sum
    · exact hflat_Jidx m
  · trans ∑ y ∈ Kidx m, wK y
    · exact sum_Jidx_eq_sum_Kidx m
    · trans ∑ p ∈ palette m, (if p.1 ∣ m then (1 : ℤ) else 0)
      · exact sum_Kidx_eq_sum_divisors m
      · exact sum_palette_eq_sigma m hm

end MetaMathlibExt
