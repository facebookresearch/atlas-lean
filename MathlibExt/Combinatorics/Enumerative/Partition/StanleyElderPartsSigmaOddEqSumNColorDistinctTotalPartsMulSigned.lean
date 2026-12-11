/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts

/-!
# Odd-divisor sum via distinct n-color partitions and signed partition counts

We prove that the sum of the odd divisors is the convolution of the total number of
parts over distinct `n`-color partitions with the signed partition counts. The proof
marks a distinguished colored part, cancels the signed counts over all partitions
against the distinct ones avoiding the marked color, and evaluates the remaining
signed divisor sum by strong induction on `m`, closing odd `m` directly and reducing
even `m = 2m'` to `m'`.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Corollary 9.
-/

namespace MetaMathlibExt

open Finset

private def colorsUpTo (m : ℕ) : Finset (ℕ × ℕ) := (nColorPartsUpTo m).toFinset

private theorem mem_colorsUpTo {m : ℕ} {c : ℕ × ℕ} :
    c ∈ colorsUpTo m ↔ 1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ m := by
  simp only [colorsUpTo, List.mem_toFinset, mem_nColorPartsUpTo]

private theorem sum_filter_card_comm (D : Finset (Multiset (ℕ × ℕ)))
    (C : Finset (ℕ × ℕ)) :
    (∑ s ∈ D, (C.filter fun c => c ∈ s).card) =
      ∑ c ∈ C, (D.filter fun s => c ∈ s).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

private theorem distinctTotal_eq_sum_colors (k m : ℕ) (hkm : k ≤ m) :
    ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card =
      ∑ c ∈ colorsUpTo m,
        (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card := by
  calc
    _ = ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
        ((colorsUpTo m).filter fun c => c ∈ s).card := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨hsmem, hnd⟩ := mem_filter.mp hs
      obtain ⟨hvalid, hsum⟩ := (mem_nColorPartitions k s).mp hsmem
      rw [← Multiset.toFinset_card_of_nodup hnd]
      congr 1
      ext c
      simp only [mem_filter, Multiset.mem_toFinset]
      constructor
      · intro hc
        refine ⟨?_, hc⟩
        rw [mem_colorsUpTo]
        obtain ⟨hc1, hc2⟩ := hvalid c hc
        refine ⟨hc1, hc2, ?_⟩
        have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hc)
        exact hle.trans (hsum.le.trans hkm)
      · exact fun h => h.2
    _ = _ := sum_filter_card_comm _ _

private theorem card_mem_distinct_eq_card_not_mem (c : ℕ × ℕ)
    (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1) (k : ℕ) (hk : c.1 ≤ k) :
    (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card =
      (((nColorPartitions (k - c.1)).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card := by
  let insertPart : Multiset (ℕ × ℕ) ↪ Multiset (ℕ × ℕ) :=
    ⟨Multiset.cons c, fun _ _ => (Multiset.cons_inj_right c).mp⟩
  have h : ((nColorPartitions k).filter fun s => s.Nodup).filter (fun s => c ∈ s) =
      (((nColorPartitions (k - c.1)).filter fun s => s.Nodup).filter
        fun s => c ∉ s).map insertPart := by
    ext s
    simp only [mem_filter, mem_nColorPartitions, mem_map, insertPart]
    constructor
    · rintro ⟨⟨⟨hvalid, hsum⟩, hnd⟩, hmem⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons] at hvalid hsum hnd
      exact ⟨t, ⟨⟨⟨hvalid.2, by omega⟩, hnd.2⟩, hnd.1⟩, rfl⟩
    · rintro ⟨t, ⟨⟨⟨hvalid, hsum⟩, hnd⟩, habsent⟩, he⟩
      change c ::ₘ t = s at he
      subst s
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons, Multiset.mem_cons_self, and_true, hsum]
      exact ⟨⟨⟨hc, hvalid⟩, by omega⟩, habsent, hnd⟩
  rw [h, card_map]

private theorem card_mem_distinct_eq_zero (c : ℕ × ℕ) (k : ℕ) (hk : k < c.1) :
    (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card = 0 := by
  rw [card_eq_zero]
  ext s
  simp only [mem_filter, notMem_empty]
  constructor
  · rintro ⟨⟨hsmem, -⟩, hmem⟩
    have hsum := ((mem_nColorPartitions k s).mp hsmem).2
    have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hmem)
    omega
  · exact fun h => h.elim

private theorem sum_marked_eq_sum_range (c : ℕ × ℕ) (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1)
    (m : ℕ) (hcm : c.1 ≤ m) :
    ∑ k ∈ Icc 1 m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
        fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) =
      ∑ j ∈ range (m - c.1 + 1), ((((nColorPartitions j).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - c.1 - j), (-1 : ℤ) ^ s.card) := by
  obtain ⟨hc1, hc2⟩ := hc
  have hsub : ∑ k ∈ (Icc 1 m).filter (fun k => c.1 ≤ k),
      ((((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) =
      ∑ k ∈ Icc 1 m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
        fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) :=
    sum_subset (filter_subset _ _) (fun k hkIcc hk => by
      have hlt : k < c.1 :=
        lt_of_not_ge (fun h => hk (mem_filter.mpr ⟨hkIcc, h⟩))
      rw [card_mem_distinct_eq_zero c k hlt, Nat.cast_zero, zero_mul])
  have hfilter : (Icc 1 m).filter (fun k => c.1 ≤ k) = Icc c.1 m := by
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  have hIco : Icc c.1 m = Ico c.1 (m + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [← hsub, hfilter, hIco, sum_Ico_eq_sum_range]
  have hlen : m + 1 - c.1 = m - c.1 + 1 := by omega
  rw [hlen]
  refine sum_congr rfl fun j _ => ?_
  rw [card_mem_distinct_eq_card_not_mem c ⟨hc1, hc2⟩ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  have hidx : m - (c.1 + j) = m - c.1 - j := by omega
  rw [hidx]

private theorem coe_le_of_mem_powerset_erase {u : Multiset (ℕ × ℕ)}
    {T : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hT : T ∈ (u.toFinset.erase c).powerset) : T.val ≤ u :=
  (Multiset.le_iff_subset T.nodup).mpr fun _ hx =>
    Multiset.mem_toFinset.mp (mem_erase.mp (mem_powerset.mp hT hx)).2

private theorem sum_powerset_neg_one_pow (S : Finset (ℕ × ℕ)) (n : ℕ)
    (hle : S.card ≤ n) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (n - T.card) =
      if S = ∅ then (-1 : ℤ) ^ n else 0 := by
  have hexp : ∀ T ∈ S.powerset,
      (-1 : ℤ) ^ (n - T.card) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card := by
    intro T hT
    have hTS : T.card ≤ S.card := card_le_card (mem_powerset.mp hT)
    have hle' : T.card ≤ n := hTS.trans hle
    have h1 : (-1 : ℤ) ^ (n - T.card) * (-1 : ℤ) ^ T.card = (-1 : ℤ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hle']
    have hsq : (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have h2 : ((-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card) * (-1 : ℤ) ^ T.card =
        (-1 : ℤ) ^ n := by
      rw [mul_assoc, hsq, mul_one]
    exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) (h1.trans h2.symm)
  rw [sum_congr rfl hexp, ← mul_sum, Finset.sum_powerset_neg_one_pow_card]
  by_cases hS : S = ∅ <;> simp [hS]

private theorem erase_eq_empty_iff_forall_eq (u : Multiset (ℕ × ℕ)) (c : ℕ × ℕ) :
    (u.toFinset.erase c = ∅) ↔ (∀ x ∈ u, x = c) := by
  constructor
  · intro he x hx
    by_contra hne
    have hmem : x ∈ u.toFinset.erase c :=
      mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr hx⟩
    rw [he] at hmem
    exact absurd hmem (notMem_empty x)
  · intro h
    ext x
    simp only [mem_erase, Multiset.mem_toFinset, notMem_empty]
    exact iff_false_intro (fun hcon => hcon.1 (h x hcon.2))

private theorem sum_signed_cancel (c : ℕ × ℕ) (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1)
    (N : ℕ) :
    ∑ j ∈ range (N + 1), ((((nColorPartitions j).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (N - j), (-1 : ℤ) ^ s.card) =
      if c.1 ∣ N then (-1 : ℤ) ^ (N / c.1) else 0 := by
  have hexpand : ∑ j ∈ range (N + 1), ((((nColorPartitions j).filter
          fun s => s.Nodup).filter fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (N - j), (-1 : ℤ) ^ s.card) =
      ∑ a ∈ (range (N + 1)).sigma (fun j =>
        ((((nColorPartitions j).filter fun s => s.Nodup).filter
          fun s => c ∉ s).sigma fun _ => nColorPartitions (N - j))),
        (-1 : ℤ) ^ (a.2.2.card) := by
    simp only [sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hbij : ∑ a ∈ (range (N + 1)).sigma (fun j =>
        ((((nColorPartitions j).filter fun s => s.Nodup).filter
          fun s => c ∉ s).sigma fun _ => nColorPartitions (N - j))),
        (-1 : ℤ) ^ (a.2.2.card) =
      ∑ b ∈ (nColorPartitions N).sigma (fun u => (u.toFinset.erase c).powerset),
        (-1 : ℤ) ^ (b.1.card - b.2.card) := by
    refine sum_nbij' (fun a => ⟨a.2.1 + a.2.2, a.2.1.toFinset⟩)
      (fun b => ⟨(b.2.val.map Prod.fst).sum, b.2.val, b.1 - b.2.val⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨j, t, s⟩ := a
      simp only [mem_sigma, mem_filter] at ha ⊢
      obtain ⟨hj, ⟨⟨⟨htP, hnd⟩, hcnt⟩, hsP⟩⟩ := ha
      refine ⟨?_, mem_powerset.mpr ?_⟩
      · refine (mem_nColorPartitions N _).mpr ⟨?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_add.mp hx with hxt | hxs
          · exact ((mem_nColorPartitions j t).mp htP).1 x hxt
          · exact ((mem_nColorPartitions (N - j) s).mp hsP).1 x hxs
        · have htsum := ((mem_nColorPartitions j t).mp htP).2
          have hssum := ((mem_nColorPartitions (N - j) s).mp hsP).2
          have hjN : j ≤ N := by
            have hlt := mem_range.mp hj
            omega
          rw [Multiset.map_add, Multiset.sum_add, htsum, hssum,
            Nat.add_sub_cancel' hjN]
      · intro x hx
        have hxt : x ∈ t := Multiset.mem_toFinset.mp hx
        have hsub : x ∈ (t + s).toFinset :=
          Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl hxt))
        refine mem_erase.mpr ⟨?_, hsub⟩
        intro heq
        exact hcnt (heq ▸ hxt)
    · intro b hb
      obtain ⟨u, T⟩ := b
      simp only [mem_sigma] at hb ⊢
      obtain ⟨huP, hT⟩ := hb
      have husum := ((mem_nColorPartitions N u).mp huP).2
      have huvalid := ((mem_nColorPartitions N u).mp huP).1
      have hTle : T.val ≤ u := coe_le_of_mem_powerset_erase hT
      have hsplit : u - T.val + T.val = u := Multiset.sub_add_cancel hTle
      have hsize : ((u - T.val).map Prod.fst).sum + (T.val.map Prod.fst).sum = N := by
        have hcon := congrArg (fun v : Multiset (ℕ × ℕ) => (v.map Prod.fst).sum)
          hsplit
        simpa [Multiset.map_add, Multiset.sum_add, husum] using hcon
      simp only [mem_filter] at ⊢
      refine ⟨?_, ⟨⟨?_, T.nodup⟩, ?_⟩, ?_⟩
      · rw [mem_range]
        omega
      · refine (mem_nColorPartitions _ _).mpr ⟨?_, rfl⟩
        intro x hx
        have hxT : x ∈ T := hx
        have hxE : x ∈ u.toFinset.erase c := mem_powerset.mp hT hxT
        have hxu : x ∈ u := Multiset.mem_toFinset.mp (mem_erase.mp hxE).2
        exact huvalid x hxu
      · intro hcon
        have hxT : c ∈ T := hcon
        have hxE := mem_powerset.mp hT hxT
        exact (mem_erase.mp hxE).1 rfl
      · refine (mem_nColorPartitions _ _).mpr ⟨?_, by omega⟩
        intro x hx
        exact huvalid x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    · intro a ha
      obtain ⟨j, t, s⟩ := a
      simp only [mem_sigma, mem_filter] at ha
      obtain ⟨hj, ⟨⟨⟨htP, hnd⟩, hcnt⟩, hsP⟩⟩ := ha
      have htsum := ((mem_nColorPartitions j t).mp htP).2
      have hcoe : t.toFinset.val = t :=
        (congrArg Finset.val (Multiset.toFinset_eq hnd)).symm
      have hsub : t + s - t.toFinset.val = s := by
        rw [hcoe, add_comm t s, Multiset.add_sub_cancel_right]
      rw [hsub, hcoe, htsum]
    · intro b hb
      obtain ⟨u, T⟩ := b
      simp only [mem_sigma] at hb
      obtain ⟨huP, hT⟩ := hb
      have hTle : T.val ≤ u := coe_le_of_mem_powerset_erase hT
      have hadd : T.val + (u - T.val) = u := by
        rw [add_comm]
        exact Multiset.sub_add_cancel hTle
      have hfin : (T.val.toFinset) = T := by
        ext x
        simp only [Multiset.mem_toFinset, Finset.mem_val]
      rw [hadd, hfin]
    · intro a ha
      obtain ⟨j, t, s⟩ := a
      simp only [mem_sigma, mem_filter] at ha
      obtain ⟨hj, ⟨⟨⟨htP, hnd⟩, hcnt⟩, hsP⟩⟩ := ha
      have hexp : (t + s).card - (t.toFinset).card = s.card := by
        rw [Multiset.card_add, Multiset.toFinset_card_of_nodup hnd,
          Nat.add_sub_cancel_left]
      rw [hexp]
  have hinner : ∀ u ∈ nColorPartitions N,
      (∑ T ∈ (u.toFinset.erase c).powerset, (-1 : ℤ) ^ (u.card - T.card)) =
        (if u.toFinset.erase c = ∅ then (-1 : ℤ) ^ u.card else 0) := by
    intro u _
    refine sum_powerset_neg_one_pow _ _ ?_
    refine (card_le_card (fun x hx => (mem_erase.mp hx).2)).trans
      (Multiset.toFinset_card_le _)
  have hfiber : ∑ u ∈ (nColorPartitions N).filter
        (fun u => u.toFinset.erase c = ∅), (-1 : ℤ) ^ u.card =
      ∑ i ∈ (range (N + 1)).filter (fun i => i * c.1 = N), (-1 : ℤ) ^ i := by
    refine sum_bij (fun u _ => u.card) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨huP, huE⟩ := mem_filter.mp hu
      have hall : ∀ x ∈ u, x = c :=
        (erase_eq_empty_iff_forall_eq u c).mp huE
      have hrep : u = Multiset.replicate u.card c :=
        Multiset.eq_replicate_of_mem hall
      have hsize := ((mem_nColorPartitions N u).mp huP).2
      have hmul : u.card * c.1 = N := by
        have hrep' : ((Multiset.replicate u.card c).map Prod.fst).sum =
            u.card * c.1 := by
          simp [Multiset.map_replicate, Multiset.sum_replicate]
        rw [← hrep] at hrep'
        rw [← hrep', hsize]
      refine mem_filter.mpr ⟨?_, hmul⟩
      rw [mem_range]
      have hle : u.card ≤ N := by
        rw [← hmul]
        exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hc.1 hc.2)
      omega
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨hu1P, hu1E⟩ := mem_filter.mp hu1
      obtain ⟨hu2P, hu2E⟩ := mem_filter.mp hu2
      have h1 : u1 = Multiset.replicate u1.card c :=
        Multiset.eq_replicate_of_mem
          ((erase_eq_empty_iff_forall_eq u1 c).mp hu1E)
      have h2 : u2 = Multiset.replicate u2.card c :=
        Multiset.eq_replicate_of_mem
          ((erase_eq_empty_iff_forall_eq u2 c).mp hu2E)
      rw [h1, h2, heq]
    · intro i hi
      obtain ⟨hiR, hii⟩ := mem_filter.mp hi
      have hP : Multiset.replicate i c ∈ nColorPartitions N := by
        refine (mem_nColorPartitions N _).mpr ⟨?_, ?_⟩
        · intro x hx
          rw [Multiset.eq_of_mem_replicate hx]
          exact hc
        · simp [Multiset.map_replicate, Multiset.sum_replicate, hii]
      refine ⟨Multiset.replicate i c, mem_filter.mpr ⟨hP, ?_⟩, ?_⟩
      · exact (erase_eq_empty_iff_forall_eq _ c).mpr
          (fun x hx => Multiset.eq_of_mem_replicate hx)
      · exact Multiset.card_replicate i c
    · intro u hu
      rfl
  have hfinal : ∑ i ∈ (range (N + 1)).filter (fun i => i * c.1 = N),
        (-1 : ℤ) ^ i =
      if c.1 ∣ N then (-1 : ℤ) ^ (N / c.1) else 0 := by
    have hqpos : 0 < c.1 := lt_of_lt_of_le hc.1 hc.2
    by_cases hdvd : c.1 ∣ N
    · rw [ite_eq_left hdvd]
      have hsing : (range (N + 1)).filter (fun i => i * c.1 = N) = {N / c.1} := by
        ext i
        simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hlt, hii⟩
          have h1 : i * c.1 / c.1 = i := Nat.mul_div_cancel i hqpos
          rw [hii] at h1
          exact h1.symm
        · rintro rfl
          refine ⟨?_, Nat.div_mul_cancel hdvd⟩
          have hle := Nat.div_le_self N c.1
          omega
      rw [hsing, sum_singleton]
    · rw [ite_eq_right hdvd]
      have hempty : (range (N + 1)).filter (fun i => i * c.1 = N) = ∅ := by
        ext i
        simp only [mem_filter, mem_range, notMem_empty]
        exact iff_false_intro (fun h =>
          hdvd ⟨i, by rw [mul_comm c.1 i]; exact h.2.symm⟩)
      rw [hempty, sum_empty]
  calc
    _ = ∑ u ∈ nColorPartitions N,
        ∑ T ∈ (u.toFinset.erase c).powerset, (-1 : ℤ) ^ (u.card - T.card) := by
      rw [hexpand, hbij, sum_sigma]
    _ = ∑ u ∈ (nColorPartitions N).filter (fun u => u.toFinset.erase c = ∅),
        (-1 : ℤ) ^ u.card := by
      rw [sum_congr rfl hinner, ← Finset.sum_filter]
    _ = _ := hfiber.trans hfinal

private theorem sum_colorsUpTo_eq (m : ℕ) (F : ℕ → ℤ) :
    ∑ c ∈ colorsUpTo m, F c.1 = ∑ q ∈ Icc 1 m, (q : ℤ) * F q := by
  have hbij : ∑ c ∈ colorsUpTo m, F c.1 =
      ∑ a ∈ (Icc 1 m).sigma (fun q => Icc 1 q), F a.1 := by
    refine sum_nbij' (fun c => ⟨c.1, c.2⟩) (fun a => (a.1, a.2)) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_colorsUpTo] at hc
      obtain ⟨hc1, hc2, hcm⟩ := hc
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hc1.trans hc2, hcm⟩,
        mem_Icc.mpr ⟨hc1, hc2⟩⟩
    · intro a ha
      obtain ⟨q, j⟩ := a
      simp only [mem_sigma, mem_Icc] at ha
      obtain ⟨⟨hq1, hqm⟩, hj1, hjq⟩ := ha
      rw [mem_colorsUpTo]
      exact ⟨hj1, hjq, hqm⟩
    · intro c hc
      rfl
    · intro a ha
      obtain ⟨q, j⟩ := a
      rfl
    · intro c hc
      rfl
  rw [hbij, sum_sigma]
  refine sum_congr rfl fun q _ => ?_
  have hred : ∀ s ∈ Icc 1 q, F (⟨q, s⟩ : Sigma fun _ : ℕ => ℕ).1 = F q :=
    fun s _ => rfl
  rw [sum_congr rfl hred, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

private theorem ledger_eq (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    (if q ∣ m - q then (-1 : ℤ) ^ ((m - q) / q) else 0) =
      (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0) := by
  have hm1 : 1 ≤ m := hq1.trans hqm
  have hqpos : 0 < q := hq1
  have hiff : q ∣ m - q ↔ q ∣ m := by
    constructor
    · intro h
      have h2 := Nat.dvd_add h (dvd_refl q)
      rwa [Nat.sub_add_cancel hqm] at h2
    · intro h
      exact Nat.dvd_sub h (dvd_refl q)
  by_cases hd : q ∣ m
  · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
    obtain ⟨b, hb⟩ := hd
    have hdiv1 : m / q = b := Nat.div_eq_of_eq_mul_right hqpos hb
    have hsub : m - q = q * (b - 1) := by
      cases b with
      | zero => simp [hb]
      | succ b' => simp [hb, Nat.mul_succ]
    have hdiv2 : (m - q) / q = b - 1 :=
      Nat.div_eq_of_eq_mul_right hqpos hsub
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hb; omega)
    have heq : b - 1 + 2 = b + 1 := by omega
    have h2 : (-1 : ℤ) ^ (2 : ℕ) = 1 := by norm_num
    rw [hdiv2, hdiv1, ← heq, pow_add, h2, mul_one]
  · rw [ite_eq_right (fun h => hd (hiff.mp h)), ite_eq_right hd]

private theorem odd_dvd_add_self_iff {d m' : ℕ} (hodd : Odd d) :
    d ∣ m' + m' ↔ d ∣ m' := by
  constructor
  · intro h
    have hndvd : ¬ 2 ∣ d := by
      intro h2dvd
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
    have hcop : Nat.Coprime d 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hndvd).symm
    have h2 : d ∣ 2 * m' := by
      rw [← two_mul] at h
      exact h
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h2
  · intro h
    have h2 : d ∣ 2 * m' := dvd_mul_of_dvd_right h 2
    rwa [← two_mul]

private theorem sum_ledger_eq_sigmaOdd : ∀ (m : ℕ), 1 ≤ m →
    (∑ q ∈ Icc 1 m, (q : ℤ) * (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0)) =
      (sigmaOdd m : ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hodd : Odd m
    · have hterm : ∀ q ∈ Icc 1 m,
          (q : ℤ) * (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0) =
            (if q ∣ m then (q : ℤ) else 0) := by
        intro q _
        by_cases hqdvd : q ∣ m
        · rw [ite_eq_left hqdvd, ite_eq_left hqdvd]
          have hdivodd : Odd (m / q) := by
            have hmul := (Nat.div_mul_cancel hqdvd).symm
            have hodd' : Odd ((m / q) * q) := hmul ▸ hodd
            exact (Nat.odd_mul.mp hodd').1
          have hsign : (-1 : ℤ) ^ (m / q + 1) = 1 := hdivodd.add_one.neg_one_pow
          rw [hsign, mul_one]
        · rw [ite_eq_right hqdvd, ite_eq_right hqdvd, mul_zero]
      rw [sum_congr rfl hterm, ← Finset.sum_filter]
      have hdiv : (Icc 1 m).filter (fun q => q ∣ m) = m.divisors := by
        ext d
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd1, hdm⟩, hdvd⟩
          exact ⟨hdvd, by omega⟩
        · rintro ⟨hdvd, -⟩
          refine ⟨⟨?_, ?_⟩, hdvd⟩
          · rcases Nat.eq_zero_or_pos d with rfl | hpos
            · exfalso
              rw [zero_dvd_iff] at hdvd
              omega
            · exact hpos
          · exact Nat.le_of_dvd (by omega : 0 < m) hdvd
      have hodd_filter : m.divisors.filter Odd = m.divisors := by
        apply Finset.filter_true_of_mem
        intro d hd
        exact (Odd.of_dvd_nat hodd (Nat.mem_divisors.mp hd).1)
      rw [hdiv, ← hodd_filter]
      simp only [sigmaOdd, Nat.cast_sum]
    · have heven : Even m := Nat.not_odd_iff_even.mp hodd
      obtain ⟨m', rfl⟩ := heven
      have hm'1 : 1 ≤ m' := by omega
      have hm'lt : m' < m' + m' := by omega
      have ih' := ih m' hm'lt hm'1
      have hsplit := Finset.sum_filter_add_sum_filter_not (Icc 1 (m' + m'))
        (fun q => Odd q)
        (fun q => (q : ℤ) * (if q ∣ m' + m' then (-1 : ℤ) ^ ((m' + m') / q + 1)
          else 0))
      rw [← hsplit]
      have hodd_part : ∑ q ∈ (Icc 1 (m' + m')).filter (fun q => Odd q),
          (q : ℤ) * (if q ∣ m' + m' then (-1 : ℤ) ^ ((m' + m') / q + 1) else 0) =
          -(sigmaOdd m' : ℤ) := by
        have hterm : ∀ q ∈ (Icc 1 (m' + m')).filter (fun q => Odd q),
            (q : ℤ) * (if q ∣ m' + m' then (-1 : ℤ) ^ ((m' + m') / q + 1) else 0) =
              (if q ∣ m' then (-(q : ℤ)) else 0) := by
          intro q hq
          obtain ⟨hqIcc, hqodd⟩ := mem_filter.mp hq
          have hdvd : q ∣ m' + m' ↔ q ∣ m' := odd_dvd_add_self_iff hqodd
          by_cases hqdvd : q ∣ m'
          · rw [ite_eq_left (hdvd.mpr hqdvd), ite_eq_left hqdvd]
            have hqpos : 0 < q := by
              rcases Nat.eq_zero_or_pos q with rfl | hpos
              · exfalso
                rw [zero_dvd_iff] at hqdvd
                omega
              · exact hpos
            obtain ⟨t, ht⟩ := hqdvd
            have hdiv : (m' + m') / q = 2 * t := by
              have heq : m' + m' = q * (2 * t) := by rw [ht]; ring
              rw [heq]
              exact Nat.mul_div_cancel_left _ hqpos
            have hsign : (-1 : ℤ) ^ ((m' + m') / q + 1) = -1 := by
              have hodd_exp : Odd ((m' + m') / q + 1) := by
                rw [hdiv]
                exact ⟨t, rfl⟩
              exact hodd_exp.neg_one_pow
            rw [hsign]
            ring
          · rw [ite_eq_right (fun h => hqdvd (hdvd.mp h)), ite_eq_right hqdvd,
              mul_zero]
        rw [sum_congr rfl hterm]
        have hneg : ∀ q ∈ (Icc 1 (m' + m')).filter (fun q => Odd q),
            (if q ∣ m' then (-(q : ℤ)) else 0) =
              - (if q ∣ m' then (q : ℤ) else 0) := by
          intro q _
          by_cases h : q ∣ m' <;> simp [h]
        rw [sum_congr rfl hneg, sum_neg_distrib]
        congr 1
        rw [← Finset.sum_filter]
        have hfil : ((Icc 1 (m' + m')).filter fun q => Odd q).filter
            (fun q => q ∣ m') = m'.divisors.filter Odd := by
          ext d
          simp only [mem_filter, mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨⟨hd1, hdm⟩, hodd⟩, hdvd⟩
            exact ⟨⟨hdvd, by omega⟩, hodd⟩
          · rintro ⟨⟨hdvd, -⟩, hodd⟩
            have hd1 : 1 ≤ d := by
              rcases Nat.eq_zero_or_pos d with rfl | hpos
              · exfalso
                rw [zero_dvd_iff] at hdvd
                omega
              · exact hpos
            have hdm : d ≤ m' + m' :=
              (Nat.le_of_dvd (by omega : 0 < m') hdvd).trans (by omega)
            exact ⟨⟨⟨hd1, hdm⟩, hodd⟩, hdvd⟩
        rw [hfil]
        simp only [sigmaOdd, Nat.cast_sum]
      have heven_part : ∑ q ∈ (Icc 1 (m' + m')).filter (fun q => ¬ Odd q),
          (q : ℤ) * (if q ∣ m' + m' then (-1 : ℤ) ^ ((m' + m') / q + 1) else 0) =
          2 * (∑ q ∈ Icc 1 m',
            (q : ℤ) * (if q ∣ m' then (-1 : ℤ) ^ (m' / q + 1) else 0)) := by
        have hbij : ∑ q ∈ (Icc 1 (m' + m')).filter (fun q => ¬ Odd q),
            (q : ℤ) * (if q ∣ m' + m' then (-1 : ℤ) ^ ((m' + m') / q + 1) else 0) =
            ∑ q' ∈ Icc 1 m',
              2 * ((q' : ℤ) * (if q' ∣ m' then (-1 : ℤ) ^ (m' / q' + 1) else 0)) := by
          refine sum_bij (fun q _ => q / 2) ?_ ?_ ?_ ?_
          · intro q hq
            obtain ⟨hqIcc, hqeven⟩ := mem_filter.mp hq
            obtain ⟨hq1, hqm⟩ := mem_Icc.mp hqIcc
            have hq2 : 2 ≤ q := by
              have hevenq : Even q := Nat.not_odd_iff_even.mp hqeven
              obtain ⟨r, rfl⟩ := hevenq
              omega
            refine mem_Icc.mpr ⟨?_, ?_⟩ <;> omega
          · intro q1 h1 q2 h2 heq
            obtain ⟨hq1Icc, hq1even⟩ := mem_filter.mp h1
            obtain ⟨hq2Icc, hq2even⟩ := mem_filter.mp h2
            have e1 : Even q1 := Nat.not_odd_iff_even.mp hq1even
            have e2 : Even q2 := Nat.not_odd_iff_even.mp hq2even
            obtain ⟨r1, rfl⟩ := e1
            obtain ⟨r2, rfl⟩ := e2
            have hr : r1 = r2 := by omega
            rw [hr]
          · intro q' hq'
            obtain ⟨hq1, hqm⟩ := mem_Icc.mp hq'
            refine ⟨q' + q', mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
            · exact mem_Icc.mpr ⟨by omega, by omega⟩
            · exact Nat.not_odd_iff_even.mpr ⟨q', rfl⟩
            · omega
          · intro q hq
            obtain ⟨hqIcc, hqeven⟩ := mem_filter.mp hq
            have hevenq : Even q := Nat.not_odd_iff_even.mp hqeven
            obtain ⟨r, rfl⟩ := hevenq
            have hrpos : 0 < r := by
              rcases Nat.eq_zero_or_pos r with rfl | hpos
              · exfalso
                obtain ⟨h1, -⟩ := mem_Icc.mp hqIcc
                omega
              · exact hpos
            have hr2 : (r + r) / 2 = r := by omega
            have hdvd : r + r ∣ m' + m' ↔ r ∣ m' := by
              rw [← two_mul, ← two_mul]
              exact Nat.mul_dvd_mul_iff_left (by decide)
            rw [hr2]
            by_cases hr : r ∣ m'
            · rw [ite_eq_left (hdvd.mpr hr), ite_eq_left hr]
              have hexp : (m' + m') / (r + r) = m' / r := by
                obtain ⟨t, ht⟩ := hr
                have h1 : (m' + m') / (r + r) = t := by
                  have heq : m' + m' = (r + r) * t := by rw [ht]; ring
                  exact Nat.div_eq_of_eq_mul_right (by omega : 0 < r + r) heq
                have h2 : m' / r = t := Nat.div_eq_of_eq_mul_right hrpos ht
                rw [h1, h2]
              rw [hexp]
              push_cast
              ring
            · rw [ite_eq_right (fun h => hr (hdvd.mp h)), ite_eq_right hr]
              ring
        rw [hbij, mul_sum]
      have hsigma : (sigmaOdd (m' + m') : ℤ) = (sigmaOdd m' : ℤ) := by
        have hfil : (m' + m').divisors.filter Odd = m'.divisors.filter Odd := by
          ext d
          simp only [mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hdvd, hne⟩, hodd⟩
            refine ⟨⟨?_, ?_⟩, hodd⟩
            · exact (odd_dvd_add_self_iff hodd).mp hdvd
            · omega
          · rintro ⟨⟨hdvd, -⟩, hodd⟩
            refine ⟨⟨?_, ?_⟩, hodd⟩
            · exact (odd_dvd_add_self_iff hodd).mpr hdvd
            · omega
        simp only [sigmaOdd, Nat.cast_sum, hfil]
      rw [hodd_part, heven_part, ih', hsigma]
      ring

/-- **Odd-divisor sum via distinct $n$-color partitions and signed partition counts.** For
$r \ge 0$ let $C_o(D, r)$ (resp. $C_e(D, r)$) be the total number of parts over the $n$-color
partitions of $r$ into an odd (resp. even) number of distinct colored parts, and let
$C_{e-o}(r) = \sum_\lambda (-1)^{\ell(\lambda)}$, the sum running over all $n$-color partitions
$\lambda$ of $r$, where $\ell(\lambda)$ is the number of parts of $\lambda$ counted with
multiplicity. Then for every $m \ge 1$,
$$\sigma_{\mathrm{odd}}(m) =
\sum_{k=1}^{m} \bigl(C_o(D, k) + C_e(D, k)\bigr)\, C_{e-o}(m-k),$$
where $\sigma_{\mathrm{odd}}(m)$ is the sum of the odd divisors of $m$.

This is the reading given by the paper's derivation from Theorem 8 and Eq. (3). As printed,
with the number $C(D, k)$ of $n$-color partitions of $k$ into distinct colored parts in place
of $C_o(D, k) + C_e(D, k)$, it fails at $m = 3$: $\sigma_{\mathrm{odd}}(3) = 4$, but
$\sum_{k=1}^{3} C(D, k)\, C_{e-o}(3-k) = 1 \cdot (-1) + 2 \cdot (-1) + 5 \cdot 1 = 2$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 9 (`integers-2025-A94-cor-9`). -/
public theorem sigmaOdd_eq_sum_nColor_distinctTotalParts_mul_signed (m : ℕ) (hm : 1 ≤ m) :
    (sigmaOdd m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card) +
            ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℤ) *
          ∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card
    := by
  have hmerge : ∀ k : ℕ,
      (∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card) +
        ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card =
        ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card := by
    intro k
    have h := Finset.sum_filter_add_sum_filter_not
      ((nColorPartitions k).filter fun s => s.Nodup) (fun s => Odd s.card)
      Multiset.card
    simpa only [Finset.filter_filter, Nat.not_odd_iff_even] using h
  have hA : ∀ k ∈ Icc 1 m,
      ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card : ℕ) : ℤ) =
        ∑ c ∈ colorsUpTo m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) := by
    intro k hk
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    rw [distinctTotal_eq_sum_colors k m hkm, Nat.cast_sum]
  have hC : ∀ c ∈ colorsUpTo m,
      (∑ k ∈ Icc 1 m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card)) =
        (if c.1 ∣ m then (-1 : ℤ) ^ (m / c.1 + 1) else 0) := by
    intro c hc
    obtain ⟨hc1, hc2, hcm⟩ := mem_colorsUpTo.mp hc
    rw [sum_marked_eq_sum_range c ⟨hc1, hc2⟩ m hcm,
      sum_signed_cancel c ⟨hc1, hc2⟩ (m - c.1)]
    exact ledger_eq m c.1 (hc1.trans hc2) hcm
  calc (sigmaOdd m : ℤ)
      = ∑ q ∈ Icc 1 m, (q : ℤ) * (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0) :=
        (sum_ledger_eq_sigmaOdd m hm).symm
    _ = ∑ c ∈ colorsUpTo m,
        (if c.1 ∣ m then (-1 : ℤ) ^ (m / c.1 + 1) else 0) :=
        (sum_colorsUpTo_eq m
          (fun q => if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0)).symm
    _ = ∑ c ∈ colorsUpTo m, ∑ k ∈ Icc 1 m,
        ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) :=
        sum_congr rfl (fun c hc => (hC c hc).symm)
    _ = ∑ k ∈ Icc 1 m, ∑ c ∈ colorsUpTo m,
        ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) :=
        sum_comm
    _ = ∑ k ∈ Icc 1 m,
        ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card : ℕ) : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) := by
        refine sum_congr rfl fun k hk => ?_
        rw [hA k hk, Finset.sum_mul]
    _ = _ := by
        refine sum_congr rfl fun k _ => ?_
        rw [hmerge k]

end MetaMathlibExt
