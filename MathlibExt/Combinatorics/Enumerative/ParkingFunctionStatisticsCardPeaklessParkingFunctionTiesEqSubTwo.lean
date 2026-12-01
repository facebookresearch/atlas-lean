/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.AscentToDescentRearrangement
public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionEnds
public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionLastEntry
public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionPeaklessTieless
public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics
public import MathlibExt.Combinatorics.FineNumber
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Prod

/-!
# Peakless parking functions with all but one adjacent pair tied

This module counts peakless parking functions with exactly `n - 2` ties.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6 (arXiv:2312.16786).
-/

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
local notation "pfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f) Finset.univ

set_option quotPrecheck false in
local notation "NoPeaks" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w i < w j ∧ w k < w j)

private def ties (n : ℕ) (f : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ j : Fin n, j.val = i.val + 1 ∧ f i = f j)

private def edges (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ j : Fin n, j.val = i.val + 1)

private def block (n : ℕ) (c : ℕ) (a b : Fin n) : Fin n → Fin n :=
  fun i => if i.val < c then a else b

private lemma card_edges (n : ℕ) : (edges n).card = n - 1 := by
  rcases n with _ | m
  · rfl
  · have h : edges (m + 1) = Finset.univ.erase (Fin.last m) := by
      ext i
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, and_true, Fin.ext_iff, Fin.val_last]
      constructor
      · rintro ⟨j, hj⟩
        have := j.isLt
        omega
      · intro hi
        exact ⟨⟨i.val + 1, by omega⟩, rfl⟩
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma unique_change (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Fin n)
    (ht : (ties n f).card = n - 2) :
    ∃ c : Fin n, c.val + 1 < n ∧
      ∀ i j : Fin n, j.val = i.val + 1 → (f i ≠ f j ↔ i = c) := by
  have hsub : ties n f ⊆ edges n :=
    Finset.monotone_filter_right _ fun _ _ ⟨j, hj, _⟩ => ⟨j, hj⟩
  have hcard : (edges n \ ties n f).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_edges, ht]
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hcmem : c ∈ edges n \ ties n f := by rw [hc]; simp
  obtain ⟨he, ht⟩ := Finset.mem_sdiff.mp hcmem
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp he).2
  refine ⟨c, by have := j.isLt; omega, ?_⟩
  intro i k hik
  have hmem : (f i ≠ f k) ↔ i ∈ edges n \ ties n f := by
    simp only [Finset.mem_sdiff, edges, ties, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨⟨k, hik⟩, ?_⟩
      rintro ⟨l, hil, hfl⟩
      have : l = k := Fin.ext (hil.trans hik.symm)
      exact h (this ▸ hfl)
    · rintro ⟨_, h⟩ hfik
      exact h ⟨k, hik, hfik⟩
  rw [hmem, hc, Finset.mem_singleton]

private lemma interval_constant (n : ℕ) (f : Fin n → Fin n) (a b : Fin n)
    (hab : a ≤ b)
    (h : ∀ i j : Fin n, a ≤ i → j ≤ b → j.val = i.val + 1 → f i = f j) :
    f b = f a := by
  have aux : ∀ t (ht : t < n), a.val ≤ t → t ≤ b.val → f ⟨t, ht⟩ = f a := by
    intro t
    induction t with
    | zero =>
      intro ht hat _
      congr 1
      apply Fin.ext
      change 0 = a.val
      omega
    | succ t ih =>
      intro ht hat htb
      by_cases ha : a.val = t + 1
      · congr 1
        exact Fin.ext ha.symm
      · have ht' : t < n := by omega
        calc
          f ⟨t + 1, ht⟩ = f ⟨t, ht'⟩ := (h ⟨t, ht'⟩ ⟨t + 1, ht⟩
            (by change a.val ≤ t; omega) (by exact htb) rfl).symm
          _ = f a := ih ht' (by omega) (by omega)
  exact aux b.val b.isLt hab le_rfl

private lemma classify_blocks (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Fin n)
    (ht : (ties n f).card = n - 2) :
    ∃ c : ℕ, ∃ a b : Fin n, 0 < c ∧ c < n ∧ a ≠ b ∧ f = block n c a b := by
  obtain ⟨d, hd, hchange⟩ := unique_change n hn f ht
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨d.val + 1, hd⟩
  have hab : f a ≠ f b := by
    have had : f d = f a := interval_constant n f a d (by exact Nat.zero_le _)
      (fun i j _ hj hij => by
        apply not_ne_iff.mp
        intro hne
        have hi := (hchange i j hij).mp hne
        have := j.isLt
        change j.val ≤ d.val at hj
        rw [hi] at hij
        omega)
    rw [← had]
    exact (hchange d b rfl).mpr rfl
  refine ⟨d.val + 1, f a, f b, by omega, hd, hab, ?_⟩
  funext i
  dsimp [block]
  split_ifs with hi
  · exact interval_constant n f a i (by exact Nat.zero_le _)
      (fun j k _ hk hjk => by
        apply not_ne_iff.mp
        intro hne
        have hj := (hchange j k hjk).mp hne
        change k.val ≤ i.val at hk
        rw [hj] at hjk
        omega)
  · exact interval_constant n f b i (by change d.val + 1 ≤ i.val; omega)
      (fun j k hj _ hjk => by
        apply not_ne_iff.mp
        intro hne
        have heq := (hchange j k hjk).mp hne
        change d.val + 1 ≤ j.val at hj
        rw [heq] at hj
        omega)

private lemma card_prefix (n c : ℕ) (hc : c ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < c)).card = c := by
  by_cases hcn : c < n
  · have h : Finset.univ.filter (fun i : Fin n => i.val < c) = Finset.Iio ⟨c, hcn⟩ := by
      ext i
      simp
      rfl
    rw [h, Fin.card_Iio]
  · have h : c = n := by omega
    subst c
    simp

private lemma card_suffix (n c : ℕ) (hc : c ≤ n) :
    (Finset.univ.filter (fun i : Fin n => c ≤ i.val)).card = n - c := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => i.val < c)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h
  rw [card_prefix n c hc] at h
  omega

private lemma block_noPeaks (n c : ℕ) (a b : Fin n) : NoPeaks (block n c a b) := by
  intro i j k hij hjk h
  dsimp [block] at h
  split_ifs at h <;> omega

private lemma block_card_ties (n c : ℕ) (hc0 : 0 < c) (hcn : c < n)
    (a b : Fin n) (hab : a ≠ b) : (ties n (block n c a b)).card = n - 2 := by
  let d : Fin n := ⟨c - 1, by omega⟩
  have heq : ∀ i j : Fin n, j.val = i.val + 1 →
      (block n c a b i = block n c a b j ↔ i ≠ d) := by
    intro i j hij
    have hd : (i ≠ d) ↔ i.val + 1 ≠ c := by
      simp only [ne_eq, Fin.ext_iff, d]
      omega
    rw [hd]
    by_cases hi : i.val < c <;> by_cases hj : j.val < c <;>
      simp [block, hi, hj, hab, Ne.symm hab] <;> omega
  have hs : ties n (block n c a b) = (edges n).erase d := by
    ext i
    simp only [ties, edges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨j, hij, he⟩
      exact ⟨(heq i j hij).mp he, j, hij⟩
    · rintro ⟨hi, j, hij⟩
      exact ⟨j, hij, (heq i j hij).mpr hi⟩
  have hd : d ∈ edges n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hcn⟩, by dsimp [d]; omega⟩
  rw [hs, Finset.card_erase_of_mem hd, card_edges]
  omega

private lemma parking_prefix (n c : ℕ) (hn : 0 < n) (hc : c ≤ n)
    (v : Fin n) (hv : 0 < v.val) :
    IsParkingFunction n (block n c ⟨0, hn⟩ v) ↔ v.val ≤ c := by
  rw [isParkingFunction_iff_card_filter_ge]
  constructor
  · intro h
    have hcard : (Finset.univ.filter (fun i => v ≤ block n c ⟨0, hn⟩ v i)).card = n - c := by
      have hs : Finset.univ.filter (fun i => v ≤ block n c ⟨0, hn⟩ v i) =
          Finset.univ.filter (fun i : Fin n => c ≤ i.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i.val < c
        · simp [block, hi, Fin.le_iff_val_le_val, hv.ne']
        · simp [block, hi, not_lt.mp hi]
      rw [hs, card_suffix n c hc]
    have hb := h v
    rw [hcard] at hb
    have := v.isLt
    omega
  · intro h k
    by_cases hk : k.val = 0
    · have hs : Finset.univ.filter (fun i => k ≤ block n c ⟨0, hn⟩ v i) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [Fin.le_iff_val_le_val, hk]
      rw [hs, Finset.card_univ, Fintype.card_fin, hk, Nat.sub_zero]
    · by_cases hkv : k ≤ v
      · have hs : Finset.univ.filter (fun i => k ≤ block n c ⟨0, hn⟩ v i) =
            Finset.univ.filter (fun i : Fin n => c ≤ i.val) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i.val < c
          · simp [block, hi, Fin.le_iff_val_le_val, hk]
          · simp [block, hi, hkv, not_lt.mp hi]
        rw [hs, card_suffix n c hc]
        change k.val ≤ v.val at hkv
        omega
      · have hs : Finset.univ.filter (fun i => k ≤ block n c ⟨0, hn⟩ v i) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          by_cases hi : i.val < c <;> simp [block, hi, hkv, Fin.le_iff_val_le_val, hk]
        rw [hs, Finset.card_empty]
        exact Nat.zero_le _

private lemma parking_suffix (n c : ℕ) (hn : 0 < n) (hc : c ≤ n)
    (v : Fin n) (hv : 0 < v.val) :
    IsParkingFunction n (block n c v ⟨0, hn⟩) ↔ v.val ≤ n - c := by
  rw [isParkingFunction_iff_card_filter_ge]
  constructor
  · intro h
    have hs : Finset.univ.filter (fun i => v ≤ block n c v ⟨0, hn⟩ i) =
        Finset.univ.filter (fun i : Fin n => i.val < c) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i.val < c <;> simp [block, hi, Fin.le_iff_val_le_val, hv.ne']
    have hb := h v
    rw [hs, card_prefix n c hc] at hb
    have := v.isLt
    omega
  · intro h k
    by_cases hk : k.val = 0
    · have hs : Finset.univ.filter (fun i => k ≤ block n c v ⟨0, hn⟩ i) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [Fin.le_iff_val_le_val, hk]
      rw [hs, Finset.card_univ, Fintype.card_fin, hk, Nat.sub_zero]
    · by_cases hkv : k ≤ v
      · have hs : Finset.univ.filter (fun i => k ≤ block n c v ⟨0, hn⟩ i) =
            Finset.univ.filter (fun i : Fin n => i.val < c) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i.val < c <;> simp [block, hi, hkv, Fin.le_iff_val_le_val, hk]
        rw [hs, card_prefix n c hc]
        change k.val ≤ v.val at hkv
        omega
      · have hs : Finset.univ.filter (fun i => k ≤ block n c v ⟨0, hn⟩ i) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          by_cases hi : i.val < c <;> simp [block, hi, hkv, Fin.le_iff_val_le_val, hk]
        rw [hs, Finset.card_empty]
        exact Nat.zero_le _

private lemma classify_parking (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Fin n)
    (hf : IsParkingFunction n f) (ht : (ties n f).card = n - 2) :
    ∃ z : ℕ, ∃ v : Fin n, 0 < z ∧ z < n ∧ 0 < v.val ∧ v.val ≤ z ∧
      (f = block n z ⟨0, by omega⟩ v ∨ f = block n (n - z) v ⟨0, by omega⟩) := by
  obtain ⟨c, a, b, hc0, hcn, hab, rfl⟩ := classify_blocks n hn f ht
  obtain ⟨i, hi⟩ := Finset.card_pos.mp
    (by have h := (isParkingFunction_iff_card_filter_le n (block n c a b)).mp hf
          ⟨0, by omega⟩
        exact lt_of_lt_of_le (by decide : 0 < 1) h)
  have hi0 : block n c a b i = ⟨0, by omega⟩ :=
    Fin.ext (Nat.le_zero.mp (Finset.mem_filter.mp hi).2)
  by_cases hic : i.val < c
  · have ha : a = ⟨0, by omega⟩ := by simpa [block, hic] using hi0
    rw [ha] at hf hab ⊢
    have hb : 0 < b.val := by
      have : b.val ≠ 0 := fun h => hab (Fin.ext h.symm)
      omega
    exact ⟨c, b, hc0, hcn, hb, (parking_prefix n c (by omega) (by omega) b hb).mp hf,
      Or.inl rfl⟩
  · have hb : b = ⟨0, by omega⟩ := by simpa [block, hic] using hi0
    rw [hb] at hf hab ⊢
    have ha : 0 < a.val := by
      have : a.val ≠ 0 := fun h => hab (Fin.ext h)
      omega
    refine ⟨n - c, a, by omega, by omega, ha,
      (parking_suffix n c (by omega) (by omega) a ha).mp hf, Or.inr ?_⟩
    congr 1
    omega

private lemma block_injective (n c d : ℕ) (hc0 : 0 < c) (hcn : c < n)
    (hd0 : 0 < d) (hdn : d < n) (a b a' b' : Fin n) (hab : a ≠ b)
    (h : block n c a b = block n d a' b') : c = d ∧ a = a' ∧ b = b' := by
  have ha : a = a' := by
    have h0 := congrFun h ⟨0, by omega⟩
    simpa [block, hc0, hd0] using h0
  have hb : b = b' := by
    have hlast := congrFun h ⟨n - 1, by omega⟩
    simpa [block, show ¬n - 1 < c by omega, show ¬n - 1 < d by omega] using hlast
  refine ⟨?_, ha, hb⟩
  by_contra hcd
  rcases lt_or_gt_of_ne hcd with hlt | hgt
  · have hv := congrFun h ⟨c, hcn⟩
    have : b = a' := by simpa [block, hlt] using hv
    exact hab (ha.trans this.symm)
  · have hv := congrFun h ⟨d, hdn⟩
    have : a = b' := by simpa [block, hgt] using hv
    exact hab (this.trans hb.symm)

private def parameters (n : ℕ) : Finset ((Fin n × Fin n) × Bool) :=
  Finset.univ.filter (fun p => p.1.2 < p.1.1)

private def encode (n : ℕ) (hn : 2 ≤ n) (p : (Fin n × Fin n) × Bool)
    (hp : p ∈ parameters n) : Fin n → Fin n :=
  let v : Fin n := ⟨p.1.2.val + 1, by
    have h := (Finset.mem_filter.mp hp).2
    have := p.1.1.isLt
    change p.1.2.val < p.1.1.val at h
    omega⟩
  if p.2 then block n p.1.1.val ⟨0, by omega⟩ v
  else block n (n - p.1.1.val) v ⟨0, by omega⟩

private lemma encode_good (n : ℕ) (hn : 2 ≤ n) (p : (Fin n × Fin n) × Bool)
    (hp : p ∈ parameters n) :
    IsParkingFunction n (encode n hn p hp) ∧ NoPeaks (encode n hn p hp) ∧
      (ties n (encode n hn p hp)).card = n - 2 := by
  have hlt := (Finset.mem_filter.mp hp).2
  have hz := p.1.1.isLt
  change p.1.2.val < p.1.1.val at hlt
  have hz0 : 0 < p.1.1.val := by omega
  dsimp [encode]
  split_ifs
  · refine ⟨(parking_prefix n p.1.1.val (by omega) (by omega) _ (by simp)).mpr
        (by dsimp; omega), block_noPeaks _ _ _ _, block_card_ties _ _ hz0 hz _ _ ?_⟩
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  · refine ⟨(parking_suffix n (n - p.1.1.val) (by omega) (by omega) _ (by simp)).mpr
        (by dsimp; omega), block_noPeaks _ _ _ _,
      block_card_ties _ _ (by omega) (by omega) _ _ ?_⟩
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega

private lemma encode_injective (n : ℕ) (hn : 2 ≤ n)
    (p q : (Fin n × Fin n) × Bool) (hp : p ∈ parameters n) (hq : q ∈ parameters n)
    (h : encode n hn p hp = encode n hn q hq) : p = q := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have hpz := p.1.1.isLt
  have hqz := q.1.1.isLt
  change p.1.2.val < p.1.1.val at hp'
  change q.1.2.val < q.1.1.val at hq'
  have hfirst := congrFun h ⟨0, by omega⟩
  dsimp [encode] at h hfirst
  rcases p with ⟨⟨z, b⟩, o⟩
  rcases q with ⟨⟨z', b'⟩, o'⟩
  dsimp only [Prod.fst, Prod.snd] at hp' hq' hpz hqz
  cases o <;> cases o' <;> dsimp at h hfirst
  · obtain ⟨hc, _, hb⟩ := block_injective n (n - z.val) (n - z'.val)
      (by omega) (by omega) (by omega) (by omega) _ _ _ _
      (by intro he; have := congrArg Fin.val he; dsimp at this; omega) h
    have hv := congrArg Fin.val hb
    have ha := congrArg Fin.val hfirst
    simp [block, show 0 < n - z.val by omega, show 0 < n - z'.val by omega] at ha
    have hz : z = z' := Fin.ext (by omega)
    have hb : b = b' := Fin.ext (by omega)
    simp [hz, hb]
  · simp [block, show 0 < n - z.val by omega, show 0 < z'.val by omega] at hfirst
  · simp [block, show 0 < z.val by omega, show 0 < n - z'.val by omega] at hfirst
  · obtain ⟨hz, _, hb⟩ := block_injective n z.val z'.val
      (by omega) (by omega) (by omega) (by omega) _ _ _ _
      (by intro he; have := congrArg Fin.val he; dsimp at this; omega) h
    have hv := congrArg Fin.val hb
    dsimp at hv
    have hz : z = z' := Fin.ext hz
    have hb : b = b' := Fin.ext (by omega)
    simp [hz, hb]

private lemma encode_surjective (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Fin n)
    (hf : IsParkingFunction n f) (ht : (ties n f).card = n - 2) :
    ∃ p, ∃ hp : p ∈ parameters n, encode n hn p hp = f := by
  obtain ⟨z, v, hz0, hzn, hv0, hvz, hform⟩ := classify_parking n hn f hf ht
  let b : Fin n := ⟨v.val - 1, by have := v.isLt; omega⟩
  have hb : b < (⟨z, hzn⟩ : Fin n) := by change v.val - 1 < z; omega
  rcases hform with hform | hform
  · let p : (Fin n × Fin n) × Bool := ((⟨z, hzn⟩, b), true)
    have hp : p ∈ parameters n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    refine ⟨p, hp, ?_⟩
    rw [hform]
    dsimp [encode, p, b]
    congr 1
    apply Fin.ext
    dsimp
    omega
  · let p : (Fin n × Fin n) × Bool := ((⟨z, hzn⟩, b), false)
    have hp : p ∈ parameters n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    refine ⟨p, hp, ?_⟩
    rw [hform]
    dsimp [encode, p, b]
    congr 1
    apply Fin.ext
    dsimp
    omega

private lemma card_parameters (n : ℕ) : (parameters n).card = (n - 1) * n := by
  let t : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  have hp : parameters n = t ×ˢ (Finset.univ : Finset Bool) := by
    ext p
    simp [parameters, t]
  rw [hp, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_two]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)).offDiag) (fun p => p.2 < p.1)
  have ht : (Finset.univ : Finset (Fin n)).offDiag.filter (fun p => p.2 < p.1) = t := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, t]
    exact and_iff_right_of_imp (fun h => Ne.symm (ne_of_lt h))
  have hswap : ((Finset.univ : Finset (Fin n)).offDiag.filter (fun p => ¬p.2 < p.1)).card =
      t.card := by
    apply Finset.card_equiv (Equiv.prodComm (Fin n) (Fin n))
    intro p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Equiv.prodComm_apply, t]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.2) h.1,
      fun h => ⟨ne_of_lt h, not_lt.mpr h.le⟩⟩
  rw [ht, hswap, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hpart
  rw [hpart, Nat.sub_mul, one_mul]

/-- **Peakless parking functions with $n - 2$ ties.** For every $n \ge 2$, the number of parking
functions $(a_1, \dots, a_n)$ of length $n$ that have no peaks (no $i$ with $a_{i-1} < a_i$ and
$a_i > a_{i+1}$) and exactly $n - 2$ ties (indices $i \in \{1, \dots, n - 1\}$ with
$a_i = a_{i+1}$) is $(n - 1)n$.

The paper prints $n(n + 1)$, which contradicts its own table ($2, 6, 12, 20, 30$ for
$n = 2, \dots, 6$); its proof counts tuples with $i$ leading ones followed by $n - i \ge 1$
copies of one value, so $1 \le i \le n - 1$ and each monotone direction contributes
$\sum_{i=1}^{n-1} i$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6,
Lemma 43 (`jis-2024-24.8.6-lem-43`). -/
public theorem card_peakless_parkingFunction_ties_eq_sub_two (n : ℕ) (hn : 2 ≤ n) :
    ((pfSet n).filter (fun f => (NoPeaks f) ∧
      (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ f i = f j)).card =
        n - 2)).card = (n - 1) * n
 := by
  have hcard : (parameters n).card =
      ((pfSet n).filter (fun f => (NoPeaks f) ∧
        (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n,
          j.val = i.val + 1 ∧ f i = f j)).card = n - 2)).card := by
    apply Finset.card_bij (encode n hn)
    · intro p hp
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ties] using encode_good n hn p hp
    · intro p hp q hq
      exact encode_injective n hn p q hp hq
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact encode_surjective n hn f hf.1 hf.2.2
  rw [← hcard, card_parameters]

end

end MetaMathlibExt
