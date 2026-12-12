/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts

/-!
# Signed odd-divisor sum via n-color partitions into odd parts

We prove that the signed odd-divisor sum is the convolution of the signed total
number of parts over n-color partitions into odd parts with the number of
distinct odd n-color partitions.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Corollary 13.
* The multiplicity layers (`card_eq_sum_layers`), the removal bijection (`sum_eps_count_ge`) and
  the membership lemma `mem_oddColoredParts` adapt `card_oddPartition_eq_sum_layers`,
  `card_oddPartitions_count_ge` and the corresponding membership lemma from
  `MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartsDivisorSum`.
-/

namespace MetaMathlibExt

open Finset

private def distinctOddPartitions (m : ℕ) : Finset (Multiset (ℕ × ℕ)) :=
  (nColorPartitions m).filter fun s => s.Nodup ∧ ∀ p ∈ s, Odd p.1

private def oddList (m : ℕ) : List (ℕ × ℕ) :=
  (nColorPartsUpTo m).filter fun p => Odd p.1

private def oddColoredParts (m : ℕ) : Finset (ℕ × ℕ) :=
  (oddList m).toFinset

private lemma mem_oddColoredParts {m : ℕ} {p : ℕ × ℕ} :
    p ∈ oddColoredParts m ↔ (1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ m) ∧ Odd p.1 := by
  simp only [oddColoredParts, List.mem_toFinset]
  simp [oddList, List.mem_filter, mem_nColorPartsUpTo]

private lemma mem_oddList_of_mem_nColorPartitions (m k : ℕ) (hk : k ≤ m)
    (s : Multiset (ℕ × ℕ)) (hs : s ∈ nColorPartitions k) (hodd : ∀ p ∈ s, Odd p.1)
    (p : ℕ × ℕ) (hp : p ∈ s) : p ∈ oddList m := by
  obtain ⟨hcolors, hsize⟩ := (mem_nColorPartitions k s).mp hs
  exact List.mem_toFinset.mp (mem_oddColoredParts.mpr ⟨⟨(hcolors p hp).1, (hcolors p hp).2,
    (hsize ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)).trans hk⟩,
    hodd p hp⟩)

private def eps (s : Multiset (ℕ × ℕ)) : ℤ := (-1 : ℤ) ^ (s.card + 1)

private lemma eps_eq_one_of_odd (s : Multiset (ℕ × ℕ)) (h : Odd s.card) : eps s = 1 :=
  Even.neg_one_pow h.add_one

private lemma eps_eq_neg_one_of_even (s : Multiset (ℕ × ℕ)) (h : Even s.card) :
    eps s = -1 :=
  Odd.neg_one_pow h.add_one

private lemma diff_eq_sum_eps_card (k : ℕ) :
    (((∑ s ∈ (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
          ℕ) : ℤ) -
        ((∑ s ∈ (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
          s.card : ℕ) : ℤ)) =
      ∑ s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1), eps s * s.card := by
  classical
  have hodd : (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card) =
      (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter fun s => Odd s.card := by
    ext s
    simp only [mem_filter]
    tauto
  have heven : (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card) =
      (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter fun s => Even s.card := by
    ext s
    simp only [mem_filter]
    tauto
  rw [hodd, heven]
  have hsplit := sum_filter_add_sum_filter_not
    (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)) (fun s => Odd s.card)
    (fun s => eps s * (s.card : ℤ))
  simp only [Nat.not_odd_iff_even] at hsplit
  have hodd_sum : ∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
    (fun s => Odd s.card), eps s * (s.card : ℤ) =
      ((∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
        (fun s => Odd s.card), s.card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun s hs => by
      rw [eps_eq_one_of_odd s (mem_filter.mp hs).2, one_mul]
  have heven_sum : ∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
    (fun s => Even s.card), eps s * (s.card : ℤ) =
      -((∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
        (fun s => Even s.card), s.card : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun s hs => by
      rw [eps_eq_neg_one_of_even s (mem_filter.mp hs).2, neg_one_mul]
  rw [← hsplit, hodd_sum, heven_sum, sub_eq_add_neg]

private lemma count_mul_le_weight (k : ℕ) (s : Multiset (ℕ × ℕ))
    (hs : s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1))
    (p : ℕ × ℕ) : s.count p * p.1 ≤ k := by
  obtain ⟨-, hsize⟩ := (mem_nColorPartitions k s).mp (mem_filter.mp hs).1
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
    (Multiset.le_count_iff_replicate_le.mp (le_rfl : s.count p ≤ s.count p))
  have hweight := congrArg (fun u : Multiset (ℕ × ℕ) => (u.map Prod.fst).sum) ht
  simp only [hsize, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, smul_eq_mul] at hweight
  omega

private lemma card_eq_sum_layers (m k : ℕ) (hk : k ≤ m) (s : Multiset (ℕ × ℕ))
    (hs : s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)) :
    s.card =
      ∑ p ∈ oddColoredParts m, ((Icc 1 (m / p.1)).filter fun q => q ≤ s.count p).card := by
  have hpalette (p : ℕ × ℕ) (hp : p ∈ s) : p ∈ oddColoredParts m :=
    List.mem_toFinset.mpr (mem_oddList_of_mem_nColorPartitions m k hk s (mem_filter.mp hs).1
      (mem_filter.mp hs).2 p hp)
  rw [← Multiset.sum_count_eq_card hpalette]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨⟨hc, hcd, _⟩, _⟩ := mem_oddColoredParts.mp hp
  have hbound : s.count p ≤ m / p.1 :=
    (Nat.le_div_iff_mul_le (hc.trans hcd)).mpr ((count_mul_le_weight k s hs p).trans hk)
  have hlayers : (Icc 1 (m / p.1)).filter (fun q => q ≤ s.count p) = Icc 1 (s.count p) := by
    ext q
    simp only [mem_filter, mem_Icc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hbound⟩, h.2⟩⟩
  rw [hlayers, Nat.card_Icc, Nat.add_sub_cancel]

private def signedCount (j : ℕ) : ℤ :=
  ∑ s ∈ ((nColorPartitions j).filter fun s => ∀ p ∈ s, Odd p.1), eps s

private lemma eps_remove_replicate (s : Multiset (ℕ × ℕ)) (q : ℕ) (p : ℕ × ℕ)
    (hle : Multiset.replicate q p ≤ s) :
    eps s = (-1 : ℤ) ^ q * eps (s - Multiset.replicate q p) := by
  have hcard : s.card = (s - Multiset.replicate q p).card + q := by
    have h := congrArg Multiset.card (Multiset.sub_add_cancel hle)
    simp only [Multiset.card_add, Multiset.card_replicate] at h
    omega
  simp only [eps, hcard]
  rw [show (s - Multiset.replicate q p).card + q + 1 = q + ((s - Multiset.replicate q p).card + 1)
    by omega, pow_add]

private lemma sum_eps_count_ge (k q : ℕ) (p : ℕ × ℕ)
    (hc : 1 ≤ p.2 ∧ p.2 ≤ p.1) (hp : Odd p.1) (hq : q * p.1 ≤ k) :
    ∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
      (fun s => q ≤ s.count p), eps s =
      (-1 : ℤ) ^ q * signedCount (k - q * p.1) := by
  have hbij : ∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
    (fun s => q ≤ s.count p), eps s =
      ∑ t ∈ ((nColorPartitions (k - q * p.1)).filter fun s => ∀ p ∈ s, Odd p.1),
        (-1 : ℤ) ^ q * eps t := by
    refine sum_nbij' (fun s => s - Multiset.replicate q p)
      (fun s => s + Multiset.replicate q p) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs, hcount⟩ := mem_filter.mp hs
      obtain ⟨hs, hodd⟩ := mem_filter.mp hs
      obtain ⟨hcolors, hsize⟩ := (mem_nColorPartitions k s).mp hs
      have hrep := Multiset.le_count_iff_replicate_le.mp hcount
      have hsub {x : ℕ × ℕ} (hx : x ∈ s - Multiset.replicate q p) : x ∈ s :=
        Multiset.mem_of_le (Multiset.sub_le_self ..) hx
      have hsum : ((s - Multiset.replicate q p).map Prod.fst).sum + q * p.1 = k := by
        calc
          _ = (((s - Multiset.replicate q p) + Multiset.replicate q p).map Prod.fst).sum := by
            simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
              Multiset.sum_replicate, smul_eq_mul]
          _ = k := by rw [Multiset.sub_add_cancel hrep, hsize]
      exact mem_filter.mpr ⟨(mem_nColorPartitions _ _).mpr
        ⟨fun x hx => hcolors x (hsub hx), Nat.eq_sub_of_add_eq hsum⟩,
        fun x hx => hodd x (hsub hx)⟩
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
          Multiset.sum_replicate, smul_eq_mul, hsize, Nat.sub_add_cancel hq]
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact hodd x hx
        · rwa [Multiset.eq_of_mem_replicate hx]
    · intro s hs
      exact Multiset.sub_add_cancel
        (Multiset.le_count_iff_replicate_le.mp (mem_filter.mp hs).2)
    · intro s _
      exact Multiset.add_sub_cancel_right
    · intro s hs
      exact eps_remove_replicate s q p
        (Multiset.le_count_iff_replicate_le.mp (mem_filter.mp hs).2)
  rw [hbij]
  simp only [signedCount, mul_sum]

private def first (m : ℕ) (s t : Multiset (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  (oddList m).find? fun p => decide (p ∈ s ∨ p ∈ t)

private lemma first_eq_none_iff (m : ℕ) (s t : Multiset (ℕ × ℕ)) :
    first m s t = none ↔ ∀ p ∈ oddList m, p ∉ s ∧ p ∉ t := by
  simp only [first, List.find?_eq_none]
  constructor
  · intro h p hp
    have hfalse := h p hp
    simpa using hfalse
  · intro h p hp
    have ⟨hs, ht⟩ := h p hp
    simp [hs, ht]

private lemma first_mem_of_eq_some (m : ℕ) (s t : Multiset (ℕ × ℕ)) (p : ℕ × ℕ)
    (h : first m s t = some p) : p ∈ oddList m ∧ (p ∈ s ∨ p ∈ t) := by
  have hmem := List.mem_of_find?_eq_some h
  have htrue : (decide (p ∈ s ∨ p ∈ t)) = true := by
    have hiff := (List.find?_eq_some_iff_append (b := p)).mp h
    exact hiff.1
  simp only [decide_eq_true_eq] at htrue
  exact ⟨hmem, htrue⟩

private lemma eq_empty_of_first_none (m k r : ℕ) (hk : k ≤ m) (hr : r ≤ m)
    (s : Multiset (ℕ × ℕ)) (hs : s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1))
    (t : Multiset (ℕ × ℕ)) (ht : t ∈ distinctOddPartitions r)
    (h : first m s t = none) : s = 0 ∧ t = 0 := by
  have hs0 : s = 0 := by
    by_contra hsne
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hsne
    have hlist := mem_oddList_of_mem_nColorPartitions m k hk s (mem_filter.mp hs).1
      (mem_filter.mp hs).2 p hp
    have ⟨hs', _⟩ := (first_eq_none_iff m s t).mp h p hlist
    exact hs' hp
  have ht0 : t = 0 := by
    by_contra htne
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero htne
    have hlist := mem_oddList_of_mem_nColorPartitions m r hr t (mem_filter.mp ht).1
      (mem_filter.mp ht).2.2 p hp
    have ⟨_, ht'⟩ := (first_eq_none_iff m s t).mp h p hlist
    exact ht' hp
  exact ⟨hs0, ht0⟩

private lemma first_stable_of_agree (m : ℕ) (s t s' t' : Multiset (ℕ × ℕ)) (p0 : ℕ × ℕ)
    (h : first m s t = some p0)
    (hagree : ∀ p, p ≠ p0 → ((p ∈ s' ∨ p ∈ t') ↔ (p ∈ s ∨ p ∈ t)))
    (h' : p0 ∈ s' ∨ p0 ∈ t') :
    first m s' t' = some p0 := by
  have hP0 : p0 ∈ s ∨ p0 ∈ t := (first_mem_of_eq_some m s t p0 h).2
  obtain ⟨hdec, as, bs, heq, hpre⟩ :=
    (List.find?_eq_some_iff_append (b := p0)).mp h
  refine (List.find?_eq_some_iff_append (b := p0)).mpr ⟨by simp [h'], as, bs, heq, ?_⟩
  intro a ha
  have hfalse : ¬(a ∈ s ∨ a ∈ t) := by
    have hpre_a := hpre a ha
    simpa using hpre_a
  have hne : a ≠ p0 := by
    rintro rfl
    exact hfalse hP0
  have hnot' : ¬(a ∈ s' ∨ a ∈ t') := fun h => hfalse ((hagree a hne).mp h)
  simp [hnot']

private lemma first_toggle_of_mem_right (m : ℕ) (s t : Multiset (ℕ × ℕ)) (p0 : ℕ × ℕ)
    (h : first m s t = some p0) :
    first m (p0 ::ₘ s) (t.erase p0) = some p0 := by
  refine first_stable_of_agree m s t _ _ p0 h ?_ (Or.inl (Multiset.mem_cons_self _ _))
  intro p hne
  have hs' : p ∈ p0 ::ₘ s ↔ p ∈ s := by simp [Multiset.mem_cons, hne]
  have ht' : p ∈ t.erase p0 ↔ p ∈ t := Multiset.mem_erase_of_ne hne
  rw [hs', ht']

private lemma first_toggle_of_not_mem_right (m : ℕ) (s t : Multiset (ℕ × ℕ)) (p0 : ℕ × ℕ)
    (h : first m s t = some p0) :
    first m (s.erase p0) (p0 ::ₘ t) = some p0 := by
  refine first_stable_of_agree m s t _ _ p0 h ?_ (Or.inr (Multiset.mem_cons_self _ _))
  intro p hne
  have hs' : p ∈ s.erase p0 ↔ p ∈ s := Multiset.mem_erase_of_ne hne
  have ht' : p ∈ p0 ::ₘ t ↔ p ∈ t := by simp [Multiset.mem_cons, hne]
  rw [hs', ht']

private lemma eps_cons (p : ℕ × ℕ) (s : Multiset (ℕ × ℕ)) : eps (p ::ₘ s) = -eps s := by
  simp only [eps, Multiset.card_cons]
  rw [show s.card + 1 + 1 = (s.card + 1) + 1 by rfl, pow_succ]
  simp

private lemma eps_erase (s : Multiset (ℕ × ℕ)) (p : ℕ × ℕ) (hmem : p ∈ s) :
    eps (s.erase p) = -eps s := by
  have hcard : s.card = (s.erase p).card + 1 := by
    have h := Multiset.card_erase_of_mem hmem
    have hpos : 0 < s.card := Multiset.card_pos.mpr (by
      rintro rfl
      simp at hmem)
    rw [Nat.pred_eq_sub_one] at h
    omega
  have hmain : eps s = -eps (s.erase p) := by
    simp only [eps, hcard]
    rw [show (s.erase p).card + 1 + 1 = ((s.erase p).card + 1) + 1 by rfl, pow_succ]
    simp
  calc eps (s.erase p) = -(-eps (s.erase p)) := (neg_neg _).symm
    _ = -eps s := by rw [← hmain]

private lemma weight_cons (p : ℕ × ℕ) (s : Multiset (ℕ × ℕ)) :
    ((p ::ₘ s).map Prod.fst).sum = p.1 + (s.map Prod.fst).sum := by
  simp

private lemma weight_erase_add (s : Multiset (ℕ × ℕ)) (p : ℕ × ℕ) (hmem : p ∈ s) :
    ((s.erase p).map Prod.fst).sum + p.1 = (s.map Prod.fst).sum := by
  have h := congrArg (fun u : Multiset (ℕ × ℕ) => (u.map Prod.fst).sum)
    (Multiset.cons_erase hmem)
  have h2 : p.1 + ((s.erase p).map Prod.fst).sum = (s.map Prod.fst).sum := by
    simpa using h
  omega

private lemma toggle_mem_of_mem_right (m N k : ℕ) (hk : k ≤ N)
    (s : Multiset (ℕ × ℕ)) (hs : s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1))
    (t : Multiset (ℕ × ℕ)) (ht : t ∈ distinctOddPartitions (N - k))
    (p0 : ℕ × ℕ) (hp0 : p0 ∈ oddList m) (hmem : p0 ∈ t) :
    (p0 ::ₘ s) ∈ ((nColorPartitions (k + p0.1)).filter fun s => ∀ p ∈ s, Odd p.1) ∧
      (t.erase p0) ∈ distinctOddPartitions (N - (k + p0.1)) := by
  obtain ⟨⟨hc1, hc2, _⟩, hodd0⟩ := mem_oddColoredParts.mp (List.mem_toFinset.mpr hp0)
  obtain ⟨hs', hoddS⟩ := mem_filter.mp hs
  obtain ⟨hcolorsS, hsizeS⟩ := (mem_nColorPartitions k s).mp hs'
  obtain ⟨ht', hndT, hoddT⟩ := mem_filter.mp ht
  obtain ⟨hcolorsT, hsizeT⟩ := (mem_nColorPartitions (N - k) t).mp ht'
  have hwtT := weight_erase_add t p0 hmem
  rw [hsizeT] at hwtT
  have hdvd : p0.1 ≤ N - k := by omega
  have hk' : k + p0.1 ≤ N := by omega
  refine ⟨?_, ?_⟩
  · refine mem_filter.mpr ⟨(mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨hc1, hc2⟩
      · exact hcolorsS x hx
    · rw [weight_cons, hsizeS, add_comm]
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hodd0
      · exact hoddS x hx
  · refine mem_filter.mpr ⟨(mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      exact hcolorsT x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)
    · have hsub : ((t.erase p0).map Prod.fst).sum = (N - k) - p0.1 :=
        Nat.eq_sub_of_add_eq hwtT
      rw [hsub]
      omega
    · exact Multiset.Nodup.erase p0 hndT
    · intro x hx
      exact hoddT x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)

private lemma toggle_mem_of_not_mem_right (m N k : ℕ) (hk : k ≤ N)
    (s : Multiset (ℕ × ℕ)) (hs : s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1))
    (t : Multiset (ℕ × ℕ)) (ht : t ∈ distinctOddPartitions (N - k))
    (p0 : ℕ × ℕ) (hp0 : p0 ∈ oddList m) (hmemT : p0 ∉ t) (hmemS : p0 ∈ s) :
    (s.erase p0) ∈ ((nColorPartitions (k - p0.1)).filter fun s => ∀ p ∈ s, Odd p.1) ∧
      (p0 ::ₘ t) ∈ distinctOddPartitions (N - (k - p0.1)) := by
  obtain ⟨⟨hc1, hc2, _⟩, hodd0⟩ := mem_oddColoredParts.mp (List.mem_toFinset.mpr hp0)
  obtain ⟨hs', hoddS⟩ := mem_filter.mp hs
  obtain ⟨hcolorsS, hsizeS⟩ := (mem_nColorPartitions k s).mp hs'
  obtain ⟨ht', hndT, hoddT⟩ := mem_filter.mp ht
  obtain ⟨hcolorsT, hsizeT⟩ := (mem_nColorPartitions (N - k) t).mp ht'
  have hwtS := weight_erase_add s p0 hmemS
  rw [hsizeS] at hwtS
  have hdvd : p0.1 ≤ k := by omega
  refine ⟨?_, ?_⟩
  · refine mem_filter.mpr ⟨(mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      exact hcolorsS x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)
    · exact Nat.eq_sub_of_add_eq hwtS
    · intro x hx
      exact hoddS x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)
  · refine mem_filter.mpr ⟨(mem_nColorPartitions _ _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨hc1, hc2⟩
      · exact hcolorsT x hx
    · rw [weight_cons, hsizeT]
      omega
    · exact Multiset.nodup_cons.mpr ⟨hmemT, hndT⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hodd0
      · exact hoddT x hx

private def pairs (N : ℕ) : Finset ((_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ))) :=
  (Finset.range (N + 1)).sigma fun k =>
    (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)) ×ˢ
      (distinctOddPartitions (N - k))

private def pairEps (x : (_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ))) : ℤ :=
  eps x.2.1

private def invPair (m : ℕ) (x : (_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ))) :
    (_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ)) :=
  match first m x.2.1 x.2.2 with
  | none => x
  | some p => if p ∈ x.2.2 then ⟨x.1 + p.1, (p ::ₘ x.2.1, x.2.2.erase p)⟩
      else ⟨x.1 - p.1, (x.2.1.erase p, p ::ₘ x.2.2)⟩

private lemma invPair_mem (m N : ℕ)
    (x : (_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ))) (hx : x ∈ pairs N) :
    invPair m x ∈ pairs N := by
  obtain ⟨k, s, t⟩ := x
  have hmem := Finset.mem_sigma.mp hx
  have hkN : k < N + 1 := Finset.mem_range.mp hmem.1
  have hk : k ≤ N := Nat.lt_succ_iff.mp hkN
  have hprod := Finset.mem_product.mp hmem.2
  obtain ⟨hs, ht⟩ := hprod
  by_cases hfirst : first m s t = none
  · simp [invPair, hfirst, pairs, mem_sigma, mem_range, mem_product, hkN, hs, ht]
  · obtain ⟨p0, hp0⟩ := Option.ne_none_iff_exists.mp hfirst
    have hp0' : first m s t = some p0 := hp0.symm
    have hmem := first_mem_of_eq_some m s t p0 hp0'
    by_cases hmt : p0 ∈ t
    · have htoggle := toggle_mem_of_mem_right m N k hk s hs t ht p0 hmem.1 hmt
      have hwtT := weight_erase_add t p0 hmt
      obtain ⟨-, hsizeT⟩ := (mem_nColorPartitions (N - k) t).mp
        (mem_filter.mp ht).1
      rw [hsizeT] at hwtT
      have hd : p0.1 ≤ N - k := by omega
      have hk' : k + p0.1 ≤ N := by omega
      simp only [invPair, hp0', hmt, ↓reduceIte]
      refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hk'),
        mem_product.mpr ⟨htoggle.1, htoggle.2⟩⟩
    · have hms : p0 ∈ s := hmem.2.resolve_right hmt
      have htoggle := toggle_mem_of_not_mem_right m N k hk s hs t ht p0 hmem.1 hmt hms
      simp only [invPair, hp0', hmt, ↓reduceIte]
      refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.sub_le _ _).trans hk)),
        mem_product.mpr ⟨htoggle.1, htoggle.2⟩⟩

private lemma pairEps_invPair_of_some (m : ℕ)
    (x : (_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ))) (p0 : ℕ × ℕ)
    (h : first m x.2.1 x.2.2 = some p0) :
    pairEps (invPair m x) = -pairEps x := by
  simp only [invPair, h]
  by_cases hmt : p0 ∈ x.2.2
  · simp [hmt, pairEps, eps_cons]
  · have hms : p0 ∈ x.2.1 := (first_mem_of_eq_some m x.2.1 x.2.2 p0 h).2.resolve_right hmt
    simp [hmt, pairEps, eps_erase _ _ hms]

private lemma invPair_involutive (m N : ℕ)
    (x : (_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ))) (hx : x ∈ pairs N) :
    invPair m (invPair m x) = x := by
  obtain ⟨k, s, t⟩ := x
  have hmem := Finset.mem_sigma.mp hx
  have hkN : k < N + 1 := Finset.mem_range.mp hmem.1
  have hprod := Finset.mem_product.mp hmem.2
  obtain ⟨hs, ht⟩ := hprod
  by_cases hfirst : first m s t = none
  · have h1 : invPair m (⟨k, s, t⟩ : (_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ))) =
        ⟨k, s, t⟩ := by simp [invPair, hfirst]
    rw [h1]
    exact h1
  · obtain ⟨p0, hp0⟩ := Option.ne_none_iff_exists.mp hfirst
    have hp0' : first m s t = some p0 := hp0.symm
    by_cases hmt : p0 ∈ t
    · have hfirst' : first m (p0 ::ₘ s) (t.erase p0) = some p0 :=
        first_toggle_of_mem_right m s t p0 hp0'
      have hnd : t.Nodup := (mem_filter.mp ht).2.1
      have hnotmem : p0 ∉ t.erase p0 := hnd.notMem_erase
      simp only [invPair, hp0', hmt, ↓reduceIte]
      simp only [hfirst', hnotmem, ↓reduceIte]
      simp [Multiset.erase_cons_head, Multiset.cons_erase hmt]
    · have hms : p0 ∈ s := (first_mem_of_eq_some m s t p0 hp0').2.resolve_right hmt
      have hfirst' : first m (s.erase p0) (p0 ::ₘ t) = some p0 :=
        first_toggle_of_not_mem_right m s t p0 hp0'
      have hmem' : p0 ∈ p0 ::ₘ t := Multiset.mem_cons_self _ _
      have hwtS := weight_erase_add s p0 hms
      obtain ⟨-, hsizeS⟩ := (mem_nColorPartitions k s).mp (mem_filter.mp hs).1
      rw [hsizeS] at hwtS
      have hd : p0.1 ≤ k := by omega
      simp only [invPair, hp0', hmt, ↓reduceIte]
      simp only [hfirst', hmem', ↓reduceIte]
      simp [Nat.sub_add_cancel hd, Multiset.cons_erase hms, Multiset.erase_cons_head]

private lemma eq_zero_of_mem_oddPartitions_zero (k : ℕ) (s : Multiset (ℕ × ℕ))
    (hs : s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)) (hs0 : s = 0) : k = 0 := by
  subst hs0
  have hsize := (mem_nColorPartitions k 0).mp (mem_filter.mp hs).1 |>.2
  simpa using hsize.symm

private lemma eq_zero_of_mem_distinctOdd_zero (r : ℕ) (t : Multiset (ℕ × ℕ))
    (ht : t ∈ distinctOddPartitions r) (ht0 : t = 0) : r = 0 := by
  subst ht0
  have hsize := (mem_nColorPartitions r 0).mp (mem_filter.mp ht).1 |>.2
  simpa using hsize.symm

private lemma first_ne_none_of_mem_pairs_of_pos (m N : ℕ) (hN : N ≤ m) (hpos : 1 ≤ N)
    (x : (_ : ℕ) × (Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ))) (hx : x ∈ pairs N) :
    first m x.2.1 x.2.2 ≠ none := by
  obtain ⟨k, s, t⟩ := x
  have hmem := Finset.mem_sigma.mp hx
  have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
  have hprod := Finset.mem_product.mp hmem.2
  obtain ⟨hs, ht⟩ := hprod
  rintro hnone
  have ⟨hs0, ht0⟩ := eq_empty_of_first_none m k (N - k) (hk.trans hN)
    ((Nat.sub_le _ _).trans hN) s hs t ht hnone
  have hk0 : k = 0 := eq_zero_of_mem_oddPartitions_zero k s hs hs0
  have hr0 : N - k = 0 := eq_zero_of_mem_distinctOdd_zero (N - k) t ht ht0
  omega

private lemma sum_pairs_eq_conv (N : ℕ) :
    ∑ x ∈ pairs N, pairEps x =
      ∑ k ∈ Finset.range (N + 1), signedCount k * ((distinctOddPartitions (N - k)).card : ℤ) := by
  rw [pairs, sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  simp only [pairEps, signedCount]
  have hprod :=
    Finset.sum_product (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1))
      (distinctOddPartitions (N - k))
    (fun y : Multiset (ℕ × ℕ) × Multiset (ℕ × ℕ) => eps y.1)
  rw [hprod]
  simp only [sum_const, nsmul_eq_mul]
  rw [← mul_sum, mul_comm]

private lemma sum_pairs_eq_zero (m N : ℕ) (hN : N ≤ m) (hpos : 1 ≤ N) :
    ∑ x ∈ pairs N, pairEps x = 0 := by
  refine Finset.sum_involution (fun x _ => invPair m x) ?_ ?_ ?_ ?_
  · intro x hx
    have hne := first_ne_none_of_mem_pairs_of_pos m N hN hpos x hx
    obtain ⟨p0, hp0⟩ := Option.ne_none_iff_exists.mp hne
    have hflip := pairEps_invPair_of_some m x p0 hp0.symm
    change pairEps x + pairEps (invPair m x) = 0
    rw [hflip, add_neg_cancel]
  · intro x hx hfx heq
    change invPair m x = x at heq
    have hne := first_ne_none_of_mem_pairs_of_pos m N hN hpos x hx
    obtain ⟨p0, hp0⟩ := Option.ne_none_iff_exists.mp hne
    have hflip := pairEps_invPair_of_some m x p0 hp0.symm
    rw [heq] at hflip
    have h0 : pairEps x = 0 := by omega
    exact hfx h0
  · intro x hx
    exact invPair_mem m N x hx
  · intro x hx
    exact invPair_involutive m N x hx

private lemma nColorPartitions_zero : nColorPartitions 0 = {0} := by
  ext s
  simp only [mem_nColorPartitions, Finset.mem_singleton]
  constructor
  · rintro ⟨hcolors, hsize⟩
    by_contra hsne
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hsne
    have hpos : 1 ≤ p.1 := (hcolors p hp).1.trans (hcolors p hp).2
    have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)
    omega
  · rintro rfl
    simp

private lemma oddPartitions_zero :
    ((nColorPartitions 0).filter fun s => ∀ p ∈ s, Odd p.1) = {0} := by
  simp [nColorPartitions_zero]

private lemma distinctOddPartitions_zero : distinctOddPartitions 0 = {0} := by
  simp [distinctOddPartitions, nColorPartitions_zero]

private lemma sum_pairs_zero : ∑ x ∈ pairs 0, pairEps x = -1 := by
  have h0 : pairs 0 = {⟨0, (0, 0)⟩} := by
    ext y
    obtain ⟨k, s, t⟩ := y
    simp only [pairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_singleton, Sigma.mk.injEq]
    constructor
    · rintro ⟨hk, hs, ht⟩
      simp only [Nat.lt_succ_iff, Nat.le_zero] at hk
      subst hk
      have hs0 : s = 0 := by simpa [oddPartitions_zero] using hs
      have ht0 : t = 0 := by simpa [distinctOddPartitions_zero] using ht
      subst hs0
      subst ht0
      exact ⟨rfl, HEq.rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp [oddPartitions_zero, distinctOddPartitions_zero]
  rw [h0, Finset.sum_singleton]
  simp [pairEps, eps]

private lemma conv_eq (m N : ℕ) (hN : N ≤ m) :
    ∑ k ∈ Finset.range (N + 1), signedCount k * ((distinctOddPartitions (N - k)).card : ℤ) =
      if N = 0 then -1 else 0 := by
  rw [← sum_pairs_eq_conv]
  by_cases h0 : N = 0
  · subst h0
    rw [ite_eq_left rfl]
    exact sum_pairs_zero
  · rw [ite_eq_right h0]
    exact sum_pairs_eq_zero m N hN (Nat.one_le_iff_ne_zero.mpr h0)

private lemma neg_one_pow_succ_eq_of_odd_dvd (m d : ℕ) (hm : 1 ≤ m) (hd : Odd d)
    (hdiv : d ∣ m) : (-1 : ℤ) ^ (m / d + 1) = (-1 : ℤ) ^ (m + 1) := by
  obtain ⟨k, hk⟩ := hd
  have hdpos : 0 < d := by omega
  have hle : d ≤ m := Nat.le_of_dvd (Nat.lt_of_lt_of_le hm (Nat.le_refl _)) hdiv
  have hdiv_eq : d * (m / d) = m := Nat.mul_div_cancel' hdiv
  have hdiv_le : m / d ≤ m := Nat.div_le_self _ _
  have heven_sub : Even (d - 1) := ⟨k, by omega⟩
  have hsub_eq : m - m / d = (m / d) * (d - 1) := by
    have hd1 : d = (d - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by omega))).symm
    have hm_eq : m = (m / d) * (d - 1) + m / d := by
      calc m = d * (m / d) := hdiv_eq.symm
        _ = ((d - 1) + 1) * (m / d) := by rw [← hd1]
        _ = (m / d) * (d - 1) + m / d := by ring
    omega
  have heven : Even (m - m / d) := hsub_eq ▸ Even.mul_left heven_sub _
  have hpow : (-1 : ℤ) ^ (m - m / d) = 1 := Even.neg_one_pow heven
  have hsplit : m = (m - m / d) + m / d := (Nat.sub_add_cancel hdiv_le).symm
  have hbase : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m / d) := by
    conv_lhs => rw [hsplit, pow_add, hpow, one_mul]
  calc (-1 : ℤ) ^ (m / d + 1) = (-1 : ℤ) ^ (m / d) * (-1) := pow_succ _ _
    _ = (-1 : ℤ) ^ m * (-1) := by rw [← hbase]
    _ = (-1 : ℤ) ^ (m + 1) := (pow_succ _ _).symm

private lemma diff_expand (m k : ℕ) (hk : k ≤ m) :
    ∑ s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1), eps s * (s.card : ℤ) =
      ∑ p ∈ oddColoredParts m, ∑ q ∈ Finset.Icc 1 (m / p.1),
        ∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s := by
  classical
  calc
    _ = ∑ s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1), ∑ p ∈ oddColoredParts m,
          ∑ q ∈ Finset.Icc 1 (m / p.1), if q ≤ s.count p then eps s else 0 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [card_eq_sum_layers m k hk s hs]
      simp only [Nat.cast_sum, Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_filter,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
    _ = ∑ p ∈ oddColoredParts m, ∑ q ∈ Finset.Icc 1 (m / p.1),
          ∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
            (fun s => q ≤ s.count p), eps s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      set F1 : Finset (Multiset (ℕ × ℕ)) :=
        (nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1 with hF1
      simp only [Finset.sum_filter]
      exact Finset.sum_comm

private lemma inner_sum_eq (m : ℕ) (p : ℕ × ℕ) (hp : p ∈ oddColoredParts m)
    (q : ℕ) (hq : q ∈ Finset.Icc 1 (m / p.1)) :
    ∑ k ∈ Finset.Icc 1 m,
        (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s) *
          ((distinctOddPartitions (m - k)).card : ℤ) =
      if q * p.1 = m then (-1 : ℤ) ^ (q + 1) else 0 := by
  classical
  obtain ⟨⟨hc1, hc2, _⟩, hodd⟩ := mem_oddColoredParts.mp hp
  have hdpos : 0 < p.1 := hc1.trans hc2
  obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
  have hqd_le : q * p.1 ≤ m := (Nat.le_div_iff_mul_le hdpos).mp hq2
  have hqd_pos : 1 ≤ q * p.1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set N := m - q * p.1 with hNdef
  have hN_le : N ≤ m := Nat.sub_le _ _
  have hN_eq : N + q * p.1 = m := Nat.sub_add_cancel hqd_le
  have hfilter_empty : ∀ k ∈ Finset.Icc 1 m, ¬ q * p.1 ≤ k →
      (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
        (fun s => q ≤ s.count p) = ∅ := by
    intro k _ hnot
    rw [Finset.filter_eq_empty_iff]
    intro s hs hle
    have hcount := count_mul_le_weight k s hs p
    have hqd : q * p.1 ≤ s.count p * p.1 := Nat.mul_le_mul_right _ hle
    omega
  have hterm_zero : ∀ k ∈ Finset.Icc 1 m, k ∉ (Finset.Icc 1 m).filter (fun k => q * p.1 ≤ k) →
      (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
        (fun s => q ≤ s.count p), eps s) *
        ((distinctOddPartitions (m - k)).card : ℤ) = 0 := by
    intro k hk hnotin
    simp only [Finset.mem_filter] at hnotin
    have hnot : ¬ q * p.1 ≤ k := fun h => hnotin ⟨hk, h⟩
    rw [hfilter_empty k hk hnot, Finset.sum_empty, zero_mul]
  have hrestrict : (∑ k ∈ (Finset.Icc 1 m).filter (fun k => q * p.1 ≤ k),
        (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s) *
          ((distinctOddPartitions (m - k)).card : ℤ)) =
      ∑ k ∈ Finset.Icc 1 m,
        (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s) *
          ((distinctOddPartitions (m - k)).card : ℤ) :=
    Finset.sum_subset (Finset.filter_subset _ _) hterm_zero
  have hreindex : (∑ k ∈ (Finset.Icc 1 m).filter (fun k => q * p.1 ≤ k),
        (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s) *
          ((distinctOddPartitions (m - k)).card : ℤ)) =
      ∑ k' ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ q * (signedCount k' * ((distinctOddPartitions (N - k')).card : ℤ)) := by
    refine Finset.sum_nbij' (fun k => k - q * p.1) (fun k' => k' + q * p.1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k' hk'
      simp only [Finset.mem_range] at hk'
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      omega
    · intro k' hk'
      simp only [Finset.mem_range] at hk'
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have hqd : q * p.1 ≤ k := hk.2
      have hS := sum_eps_count_ge k q p ⟨hc1, hc2⟩ hodd hqd
      have hE : m - k = N - (k - q * p.1) := by omega
      rw [hS, hE, mul_assoc]
  rw [← hrestrict, hreindex, ← Finset.mul_sum]
  have hconv := conv_eq m N hN_le
  rw [hconv]
  by_cases hqm : q * p.1 = m
  · have hN0 : N = 0 := by omega
    simp [hN0, hqm, pow_succ]
  · have hNpos : N ≠ 0 := by omega
    simp [hNpos, hqm]

private lemma inner_single (m : ℕ) (hm : 1 ≤ m) (p : ℕ × ℕ) (hp : p ∈ oddColoredParts m) :
    ∑ q ∈ Finset.Icc 1 (m / p.1), (if q * p.1 = m then (-1 : ℤ) ^ (q + 1) else 0) =
      (if p.1 ∣ m then (-1 : ℤ) ^ (m / p.1 + 1) else 0) := by
  classical
  obtain ⟨⟨hc1, hc2, _⟩, -⟩ := mem_oddColoredParts.mp hp
  have hdpos : 0 < p.1 := hc1.trans hc2
  by_cases hdiv : p.1 ∣ m
  · have hle : p.1 ≤ m := Nat.le_of_dvd (Nat.lt_of_lt_of_le hm (Nat.le_refl _)) hdiv
    have hq0_mem : m / p.1 ∈ Finset.Icc 1 (m / p.1) :=
      Finset.mem_Icc.mpr ⟨Nat.div_pos hle hdpos, Nat.le_refl _⟩
    have hq0_eq : m / p.1 * p.1 = m := Nat.div_mul_cancel hdiv
    rw [Finset.sum_eq_single (m / p.1)]
    · simp [hq0_eq, hdiv]
    · intro q hq hne
      simp only [Finset.mem_Icc] at hq
      have hqm : ¬ q * p.1 = m := by
        rintro heq
        have hqeq : q = m / p.1 := by
          have h1 : (q * p.1) / p.1 = m / p.1 := by rw [heq]
          rwa [Nat.mul_div_cancel _ hdpos] at h1
        exact hne hqeq
      simp [hqm]
    · intro hnotin
      exact absurd hq0_mem hnotin
  · have hzero : ∀ q ∈ Finset.Icc 1 (m / p.1),
        (if q * p.1 = m then (-1 : ℤ) ^ (q + 1) else 0) = 0 := by
      intro q _
      have hqm : ¬ q * p.1 = m := fun heq => hdiv ⟨q, by rw [mul_comm]; exact heq.symm⟩
      simp [hqm]
    rw [Finset.sum_eq_zero hzero]
    simp [hdiv]

private lemma count_filter_eq_sigmaOdd (m : ℕ) (hm : 1 ≤ m) :
    ((oddColoredParts m).filter (fun p => p.1 ∣ m)).card = sigmaOdd m := by
  classical
  have hsum : (∑ _p ∈ (oddColoredParts m).filter (fun p => p.1 ∣ m), (1 : ℕ)) =
      ∑ _x ∈ (m.divisors.filter Odd).sigma (fun d => Finset.Icc 1 d), 1 := by
    refine Finset.sum_nbij' (fun p => ⟨p.1, p.2⟩) (fun x => (x.1, x.2)) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨hc1, hc2, -⟩, hodd⟩ := mem_oddColoredParts.mp hp1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp2,
        ne_of_gt (Nat.lt_of_lt_of_le hm (Nat.le_refl _))⟩, hodd⟩,
        Finset.mem_Icc.mpr ⟨hc1, hc2⟩⟩
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hdvdmem, hodd⟩ := Finset.mem_filter.mp hx1
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hdvdmem
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hx2
      have hle : x.1 ≤ m := Nat.le_of_dvd (Nat.lt_of_lt_of_le hm (Nat.le_refl _)) hdvd
      refine Finset.mem_filter.mpr ⟨mem_oddColoredParts.mpr ⟨⟨hj1, hj2, hle⟩, hodd⟩, hdvd⟩
    · intro p _; rfl
    · intro x _; rfl
  have hbij : ((oddColoredParts m).filter (fun p => p.1 ∣ m)).card =
      ((m.divisors.filter Odd).sigma (fun d => Finset.Icc 1 d)).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact hsum
  rw [hbij, Finset.card_sigma]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  rfl

private lemma outer_sum_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ oddColoredParts m, ∑ q ∈ Finset.Icc 1 (m / p.1),
        (if q * p.1 = m then (-1 : ℤ) ^ (q + 1) else 0) =
      (-1 : ℤ) ^ (m + 1) * sigmaOdd m := by
  classical
  have hinner : ∀ p ∈ oddColoredParts m,
      (∑ q ∈ Finset.Icc 1 (m / p.1), (if q * p.1 = m then (-1 : ℤ) ^ (q + 1) else 0)) =
        (if p.1 ∣ m then (-1 : ℤ) ^ (m + 1) else 0) := by
    intro p hp
    rw [inner_single m hm p hp]
    split_ifs with hdiv
    · have hodd := (mem_oddColoredParts.mp hp).2
      exact neg_one_pow_succ_eq_of_odd_dvd m p.1 hm hodd hdiv
    · rfl
  rw [Finset.sum_congr rfl hinner]
  have hfactor : ∀ p ∈ oddColoredParts m,
      (if p.1 ∣ m then (-1 : ℤ) ^ (m + 1) else 0) =
        (-1 : ℤ) ^ (m + 1) * (if p.1 ∣ m then (1 : ℤ) else 0) := by
    intro p _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  have hsum : (∑ p ∈ oddColoredParts m, (if p.1 ∣ m then (1 : ℤ) else 0)) =
      ((sigmaOdd m : ℕ) : ℤ) := by
    rw [Finset.sum_boole]
    simp [count_filter_eq_sigmaOdd m hm]
  rw [hsum]

/-- **Signed odd-divisor sum via $n$-color partitions into odd parts.** For $r \ge 0$ let
$U_o(r)$ (resp. $U_e(r)$) be the total number of parts, counted with multiplicity, over the
$n$-color partitions of $r$ in which every part has odd size and the number of parts is odd
(resp. even), and let $C(O, D, r)$ be the number of $n$-color partitions of $r$ into distinct
colored parts all of odd size. Then for every $m \ge 1$,
$$(-1)^{m+1} \sigma_{\mathrm{odd}}(m) =
\sum_{k=1}^{m} \bigl(U_o(k) - U_e(k)\bigr)\, C(O, D, m-k),$$
where $\sigma_{\mathrm{odd}}(m)$ is the sum of the odd divisors of $m$.

The subscripts of $U_o$ and $U_e$ give the parity of the number of parts. With the printed
(swapped) definition of $U_o$ and $U_e$ the identity fails at $m = 1$: the left side is $1$
and the right side is $(0 - 1) \cdot 1 = -1$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 13 (`integers-2025-A94-cor-13`). -/
public theorem neg_one_pow_mul_sigmaOdd_eq_sum_nColor_oddPartsDiff (m : ℕ) (hm : 1 ≤ m) :
    (-1 : ℤ) ^ (m + 1) * sigmaOdd m =
      ∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℤ) -
            ((∑ s ∈ (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℤ)) *
          ((nColorPartitions (m - k)).filter fun s => s.Nodup ∧ ∀ p ∈ s, Odd p.1).card := by
  classical
  have hRHS : (∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℤ) -
            ((∑ s ∈ (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℤ)) *
          ((nColorPartitions (m - k)).filter fun s => s.Nodup ∧ ∀ p ∈ s, Odd p.1).card) =
      ∑ k ∈ Finset.Icc 1 m,
        (∑ s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1), eps s * (s.card : ℤ)) *
          ((distinctOddPartitions (m - k)).card : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diff_eq_sum_eps_card]
    rfl
  rw [hRHS]
  have hexpand : (∑ k ∈ Finset.Icc 1 m,
        (∑ s ∈ ((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1), eps s * (s.card : ℤ)) *
          ((distinctOddPartitions (m - k)).card : ℤ)) =
      ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ oddColoredParts m, ∑ q ∈ Finset.Icc 1 (m / p.1),
        (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s) *
          ((distinctOddPartitions (m - k)).card : ℤ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [diff_expand m k hk2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
  rw [hexpand]
  have hswap : (∑ k ∈ Finset.Icc 1 m, ∑ p ∈ oddColoredParts m, ∑ q ∈ Finset.Icc 1 (m / p.1),
        (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s) *
          ((distinctOddPartitions (m - k)).card : ℤ)) =
      ∑ p ∈ oddColoredParts m, ∑ q ∈ Finset.Icc 1 (m / p.1), ∑ k ∈ Finset.Icc 1 m,
        (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s) *
          ((distinctOddPartitions (m - k)).card : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hswap]
  have hinner : (∑ p ∈ oddColoredParts m, ∑ q ∈ Finset.Icc 1 (m / p.1), ∑ k ∈ Finset.Icc 1 m,
        (∑ s ∈ (((nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1)).filter
          (fun s => q ≤ s.count p), eps s) *
          ((distinctOddPartitions (m - k)).card : ℤ)) =
      ∑ p ∈ oddColoredParts m, ∑ q ∈ Finset.Icc 1 (m / p.1),
        (if q * p.1 = m then (-1 : ℤ) ^ (q + 1) else 0) := by
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    exact inner_sum_eq m p hp q hq
  rw [hinner]
  exact (outer_sum_eq m hm).symm

end MetaMathlibExt
