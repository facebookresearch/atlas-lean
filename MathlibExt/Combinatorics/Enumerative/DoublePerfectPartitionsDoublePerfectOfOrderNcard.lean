/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectNcard
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectForms
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Counting double-perfect partitions of higher order

Separate the partitions according to whether the part `r + 1` occurs once or more than once.
In the second case the parts smaller than `r + 1` form a perfect partition of `2r + 1`.
-/

namespace MetaMathlibExt

open Polynomial

private abbrev P := perfectPartitionOfFactorization
private abbrev Good (a : List ℕ) := ∀ x ∈ a, 2 ≤ x
private abbrev F (t : ℕ) : Set (List ℕ) := {a | Good a ∧ a.prod = t}
private abbrev f := orderedFactorizationCount
private abbrev Pos (p : Multiset ℕ) := ∀ x ∈ p, 0 < x
private abbrev ones (k : ℕ) := Multiset.replicate k (1 : ℕ)
private abbrev subs (l : Multiset ℕ) := l.powerset.toFinset

private noncomputable def series (l : Multiset ℕ) : ℤ[X] := ∑ s ∈ subs l, X ^ s.sum
private noncomputable def interval (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, X ^ i

private theorem series_coeff (l : Multiset ℕ) (k : ℕ) :
    (series l).coeff k = (subpartitionCount l k : ℤ) := by
  classical
  simp [series, subpartitionCount, Polynomial.coeff_X_pow,
    Finset.sum_boole, eq_comm]

private theorem interval_coeff (n k : ℕ) : (interval n).coeff k = if k < n then 1 else 0 := by
  classical
  simp [interval, Polynomial.coeff_X_pow]

private theorem interval_diff (n : ℕ) : interval n * (1 - X) = 1 - X ^ n := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    rw [show interval (n + 1) = interval n + X ^ n by simp [interval, Finset.sum_range_succ],
      add_mul, ih, pow_succ]
    ring

private theorem interval_twice (n : ℕ) : interval (2 * n) = interval n * (1 + X ^ n) := by
  apply mul_right_cancel₀ (show (1 - X : ℤ[X]) ≠ 0 by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp at this)
  rw [interval_diff, mul_right_comm, interval_diff, two_mul, pow_add]
  ring

private theorem sums_le {s l : Multiset ℕ} (h : s ≤ l) : s.sum ≤ l.sum := by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

-- Distinct submultisets of disjoint blocks are pairs, not choices of positions.
private theorem series_add {p t : Multiset ℕ} (h : Disjoint p t) :
    series (p + t) = series p * series t := by
  classical
  have hinj {a b c d : Multiset ℕ} (ha : a ≤ p) (hb : b ≤ t) (hc : c ≤ p) (hd : d ≤ t)
      (he : a + b = c + d) : a = c ∧ b = d := by
    have he' : a = c := by
      ext x
      by_cases hx : x ∈ p
      · have hxt : x ∉ t := Multiset.disjoint_left.mp h hx
        have := congrArg (Multiset.count x) he
        simpa [Multiset.count_eq_zero_of_notMem (fun hm => hxt (Multiset.mem_of_le hb hm)),
          Multiset.count_eq_zero_of_notMem (fun hm => hxt (Multiset.mem_of_le hd hm))] using this
      · simp [Multiset.count_eq_zero_of_notMem (fun hm => hx (Multiset.mem_of_le ha hm)),
          Multiset.count_eq_zero_of_notMem (fun hm => hx (Multiset.mem_of_le hc hm))]
    exact ⟨he', add_left_cancel (he' ▸ he)⟩
  let u := (subs p) ×ˢ (subs t)
  have mem (z : Multiset ℕ × Multiset ℕ) : z ∈ u ↔ z.1 ≤ p ∧ z.2 ≤ t := by simp [u]
  have inj : Set.InjOn (fun z : Multiset ℕ × Multiset ℕ => z.1 + z.2) (u : Set _) := by
    intro x hx y hy he
    obtain ⟨h₁, h₂⟩ := hinj ((mem x).mp hx).1 ((mem x).mp hx).2
      ((mem y).mp hy).1 ((mem y).mp hy).2 he
    exact Prod.ext h₁ h₂
  have eq : subs (p + t) = u.image (fun z => z.1 + z.2) := by
    ext s
    simp only [Multiset.mem_toFinset, Multiset.mem_powerset, Finset.mem_image]
    constructor
    · intro hs
      refine ⟨(s ∩ p, s - p), (mem _).mpr ⟨Multiset.inter_le_right, ?_⟩, ?_⟩
      · exact tsub_le_iff_left.mpr hs
      · rw [add_comm, Multiset.sub_add_inter]
    · rintro ⟨z, hz, rfl⟩
      exact add_le_add ((mem z).mp hz).1 ((mem z).mp hz).2
  rw [series, eq, Finset.sum_image (fun x hx y hy he => inj hx hy he)]
  simp only [u, Finset.sum_product, series, Finset.sum_mul, Finset.mul_sum, Multiset.sum_add,
    pow_add]
  exact Finset.sum_comm

private theorem count_empty_sum {l : Multiset ℕ} (hp : Pos l) : subpartitionCount l 0 = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨0, Finset.ext fun s => ?_⟩
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, he⟩
    by_contra hn
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hn
    have := hp x (Multiset.mem_of_le hs hx)
    have := Multiset.sum_eq_zero_iff.mp he x hx
    omega
  · rintro rfl
    simp

private theorem count_above {l : Multiset ℕ} {k : ℕ} (hk : l.sum < k) :
    subpartitionCount l k = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs, he⟩ : s ≤ l ∧ s.sum = k := by simpa using hs
  have := sums_le hs
  omega

private theorem perfect_series {n : ℕ} {l : Multiset ℕ} (hp : IsPerfectPartition n l) :
    series l = interval (n + 1) := by
  ext k
  rw [series_coeff, interval_coeff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [count_empty_sum hp.1]
  · by_cases h : k ≤ n
    · simp [hp.2.2 k (Finset.mem_Icc.mpr ⟨hk, h⟩), show k < n + 1 by omega]
    · simp [count_above (l := l) (by rw [hp.2.1]; omega : l.sum < k), show ¬ k < n + 1 by omega]

private theorem perfect_of_series {n : ℕ} {l : Multiset ℕ} (hp : Pos l) (hs : l.sum = n)
    (he : series l = interval (n + 1)) : IsPerfectPartition n l := by
  refine ⟨hp, hs, fun k hk => ?_⟩
  have := congrArg (fun p : ℤ[X] => p.coeff k) he
  have h := (Finset.mem_Icc.mp hk).2
  simpa [series_coeff, interval_coeff, show k < n + 1 by omega] using this

private theorem double_series_iff {R T : ℕ} (hR : 0 < R) (hT : R < T) {l : Multiset ℕ}
    (hp : Pos l) (hs : l.sum = T + R - 1) :
    IsDoublePerfectOfOrder (R - 1) (T + R - 1) l ↔ series l = interval T * (1 + X ^ R) := by
  have coeff (k : ℕ) : (interval T * (1 + X ^ R)).coeff k =
      (if k < T then 1 else 0) + (if R ≤ k ∧ k < T + R then 1 else 0) := by
    rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', interval_coeff]
    split_ifs <;> simp_all [interval_coeff] <;> omega
  constructor
  · intro hl
    ext k
    rw [series_coeff, coeff]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [count_empty_sum hp, show 0 < T by omega, show ¬ R ≤ 0 by omega]
    · by_cases h : k ≤ T + R - 1
      · rw [hl.2.2 k (Finset.mem_Icc.mpr ⟨hk, h⟩)]
        split_ifs <;> omega
      · rw [count_above (by omega : l.sum < k)]
        split_ifs <;> omega
  · intro he
    refine ⟨hp, hs, fun k hk => ?_⟩
    have := congrArg (fun p : ℤ[X] => p.coeff k) he
    simp only [series_coeff, coeff] at this
    have := Finset.mem_Icc.mp hk
    split_ifs at * <;> omega

private theorem good_prod {a : List ℕ} (ha : Good a) : 0 < a.prod :=
  List.prod_pos fun x hx => by have := ha x hx; omega

private theorem good_cons {x : ℕ} {a : List ℕ} : Good (x :: a) ↔ 2 ≤ x ∧ Good a := by
  simp [Good]

private theorem good_append {a b : List ℕ} : Good (a ++ b) ↔ Good a ∧ Good b := by
  simp [Good, or_imp, forall_and]

private theorem two_le_prod {a : List ℕ} (ha : Good a) (h : a ≠ []) : 2 ≤ a.prod := by
  cases a with
  | nil => contradiction
  | cons x a =>
    obtain ⟨hx, ht⟩ := good_cons.mp ha
    exact hx.trans (Nat.le_mul_of_pos_right x (good_prod ht))

-- A part is the product of a proper prefix of the ordered factorization.
private theorem part_iff {a : List ℕ} (ha : Good a) (d : ℕ) :
    d ∈ P a ↔ ∃ b c, a = b ++ c ∧ b.prod = d ∧ c ≠ [] := by
  induction a generalizing d with
  | nil => simp [perfectPartitionOfFactorization]
  | cons x a ih =>
    obtain ⟨hx, ht⟩ := good_cons.mp ha
    constructor
    · intro hd
      rcases Multiset.mem_add.mp hd with hd | hd
      · exact ⟨[], x :: a, rfl, (Multiset.eq_of_mem_replicate hd).symm, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hd
        obtain ⟨b, c, hbc, hp, hn⟩ := (ih (d := y) ht).mp hy
        exact ⟨x :: b, c, by simp [hbc], by simp [hp], hn⟩
    · rintro ⟨b, c, he, rfl, hn⟩
      cases b with
      | nil => exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      | cons y b =>
        have htail : x = y ∧ a = b ++ c := List.cons_eq_cons.mp he
        rw [← htail.1]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr
          ⟨b.prod, (ih (d := b.prod) ht).mpr ⟨b, c, htail.2, rfl, hn⟩, rfl⟩))

private theorem part_le_half {a : List ℕ} (ha : Good a) {d : ℕ} (hd : d ∈ P a) :
    2 * d ≤ a.prod := by
  obtain ⟨b, c, rfl, rfl, hn⟩ := (part_iff ha d).mp hd
  rw [List.prod_append, mul_comm 2]
  exact Nat.mul_le_mul_left _ (two_le_prod (good_append.mp ha).2 hn)

private theorem unique_cut {a b c d : List ℕ} (ha : Good a) (hc : Good c)
    (he : a ++ b = c ++ d) (hp : a.prod = c.prod) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    by_cases h : c = []
    · subst c; simpa using he
    · have := two_le_prod hc h; simp at hp; omega
  | cons x a ih =>
    cases c with
    | nil =>
      have := two_le_prod ha (by simp)
      change (x :: a).prod = 1 at hp
      omega
    | cons y c =>
      obtain ⟨rfl, he'⟩ := List.cons_eq_cons.mp he
      obtain ⟨hx, ha'⟩ := good_cons.mp ha
      obtain ⟨hac, hbd⟩ := ih ha' (good_cons.mp hc).2 he'
        (Nat.mul_left_cancel (by omega : 0 < x) hp)
      exact ⟨congrArg _ hac, hbd⟩

private abbrev avoid (t r : ℕ) : Set (List ℕ) := {a | a ∈ F t ∧ r ∉ P a}
private abbrev clipped (t r : ℕ) := if r ∣ t then f (t / r) else 0

private theorem avoid_card {r t : ℕ} (hr : 0 < r) (ht : r < t) :
    ((avoid t r).ncard : ℤ) = f t - (f r : ℤ) * clipped t r := by
  classical
  let H : Set (List ℕ) := {a | r ∈ P a}
  have hs := Set.ncard_inter_add_ncard_sdiff_eq_ncard (F t) H (finite_and_ncard_factorizations t).1
  change ((F t) ∩ H).ncard + (avoid t r).ncard = (F t).ncard at hs
  rw [(finite_and_ncard_factorizations t).2] at hs
  suffices h : ((F t) ∩ H).ncard = f r * clipped t r by
    rw [h] at hs
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast (Nat.add_comm _ _).trans hs
  by_cases hd : r ∣ t
  · have htq : 1 < t / r := by
      have eq := Nat.mul_div_cancel' hd
      by_contra hn
      have hh := Nat.mul_le_mul_left r (show t / r ≤ 1 by omega)
      omega
    let join : List ℕ × List ℕ → List ℕ := fun z => z.1 ++ z.2
    have he : (F t) ∩ H = join '' ((F r) ×ˢ (F (t / r))) := by
      ext a
      constructor
      · rintro ⟨⟨ha, hp⟩, hm⟩
        obtain ⟨b, c, rfl, hb, -⟩ := (part_iff ha r).mp hm
        rw [List.prod_append, hb] at hp
        exact ⟨(b, c), ⟨⟨(good_append.mp ha).1, hb⟩, ⟨(good_append.mp ha).2, by
          rw [← hp, Nat.mul_div_cancel_left _ hr]⟩⟩, rfl⟩
      · rintro ⟨⟨b, c⟩, ⟨⟨hb, hp⟩, ⟨hc, hq⟩⟩, rfl⟩
        have hg := good_append.mpr ⟨hb, hc⟩
        refine ⟨⟨hg, by simp [join, hp, hq, Nat.mul_div_cancel' hd]⟩, (part_iff hg r).mpr ?_⟩
        exact ⟨b, c, rfl, hp, by rintro rfl; simp at hq; omega⟩
    have hi : Set.InjOn join ((F r) ×ˢ (F (t / r))) := by
      rintro ⟨a, b⟩ ⟨⟨ha, hp⟩, -⟩ ⟨c, d⟩ ⟨⟨hc, hq⟩, -⟩ he
      obtain ⟨h₁, h₂⟩ := unique_cut ha hc he (hp.trans hq.symm)
      exact Prod.ext h₁ h₂
    rw [he, hi.ncard_image, Set.ncard_prod, (finite_and_ncard_factorizations _).2,
      (finite_and_ncard_factorizations _).2, clipped, ite_eq_left hd]
  · have he : F t ∩ H = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro a ⟨⟨ha, hp⟩, hm⟩
      obtain ⟨b, c, rfl, rfl, -⟩ := (part_iff ha r).mp hm
      exact hd ⟨c.prod, by simpa using hp.symm⟩
    simp [he, clipped, hd]

-- Below the first doubled sum, the next distinct part must be one more than the sum
-- of the perfect block already read: a smaller part repeats a sum, a larger one skips it.
private theorem low_prefix {R : ℕ} (p t : Multiset ℕ) (hp : IsPerfectPartition p.sum p)
    (hpR : ∀ x ∈ p, x < R) (hsep : ∀ x ∈ p, ∀ y ∈ t, x < y) (hpos : Pos t)
    (hu : ∀ k, 0 < k → k < R → ∃! s : Multiset ℕ, s ≤ p + t ∧ s.sum = k) :
    ∃ b v : Multiset ℕ, p + t = b + v ∧ IsPerfectPartition b.sum b ∧
      (∀ x ∈ b, x < R) ∧ ∀ x ∈ v, R ≤ x := by
  by_cases h : ∀ x ∈ t, R ≤ x
  · exact ⟨p, t, rfl, hp, hpR, h⟩
  have ht : t ≠ 0 := by rintro rfl; simp at h
  obtain ⟨d, hd, hmin⟩ := Multiset.exists_min_image id ht
  change ∀ y ∈ t, d ≤ y at hmin
  have hdR : d < R := lt_of_not_ge fun hR => h fun x hx => hR.trans (hmin x hx)
  have hdp := hpos d hd
  have hnext : d = p.sum + 1 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hsmall | hlarge
    · obtain ⟨s, ⟨hsp, hss⟩, -⟩ := (isPerfectPartition_iff_existsUnique.mp hp).2 d (by omega)
      have hEq := (hu d hdp hdR).unique
        (show s ≤ p + t ∧ s.sum = d from ⟨hsp.trans (Multiset.le_add_right _ _), hss⟩)
        (show {d} ≤ p + t ∧ ({d} : Multiset ℕ).sum = d from
          ⟨(Multiset.singleton_le.mpr hd).trans (Multiset.le_add_left _ _), by simp⟩)
      have hmem := Multiset.mem_of_le hsp (show d ∈ s by simp [hEq])
      exact (lt_irrefl d) (hsep d hmem d hd)
    · obtain ⟨s, ⟨hs, he⟩, -⟩ := hu (p.sum + 1) (by omega) (by omega)
      have hle : s ≤ p := by
        apply Multiset.le_iff_count.mpr
        intro x
        by_cases hx : x ∈ s
        · have hx' := Multiset.le_sum_of_mem hx
          have hxt : x ∉ t := fun hm => by have := hmin x hm; omega
          simpa [Multiset.count_eq_zero_of_notMem hxt] using Multiset.count_le_of_le x hs
        · simp [Multiset.count_eq_zero_of_notMem hx]
      have := sums_le hle
      omega
  let v := t.filter (fun x => ¬ x = d)
  let c := Multiset.replicate (t.count d) d
  have hs : c + v = t := by
    simpa [v, c, Multiset.filter_eq'] using Multiset.filter_add_not (· = d) t
  have hp' : IsPerfectPartition (p + c).sum (p + c) := by
    have hbase : IsPerfectPartition (d - 1) p := by rwa [hnext, Nat.add_sub_cancel]
    have hall := perfect_add_replicate hdp hbase (t.count d)
    rwa [← hall.2.1] at hall
  have hr' : ∀ x ∈ p + c, x < R := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hpR x hx
    · exact Multiset.eq_of_mem_replicate hx ▸ hdR
  have hsep' : ∀ x ∈ p + c, ∀ y ∈ v, x < y := by
    intro x hx y hy
    obtain ⟨hyt, hyne⟩ := Multiset.mem_filter.mp hy
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hsep x hx y hyt
    · rw [Multiset.eq_of_mem_replicate hx]; exact lt_of_le_of_ne (hmin y hyt) (Ne.symm hyne)
  have he : (p + c) + v = p + t := by rw [add_assoc, hs]
  obtain ⟨b, w, hbw, hb, hbr, hwr⟩ := low_prefix (p + c) v hp' hr' hsep'
    (fun x hx => hpos x (Multiset.mem_filter.mp hx).1) (by rwa [he])
  exact ⟨b, w, he.symm.trans hbw, hb, hbr, hwr⟩
termination_by t.card
decreasing_by
  have hcard := congrArg Multiset.card hs
  have hcount := Multiset.count_pos.mpr hd
  simp only [Multiset.card_add, c, Multiset.card_replicate] at hcard
  dsimp [v] at hcard
  omega

private theorem separated {p t : Multiset ℕ} {R : ℕ} (hp : ∀ x ∈ p, x < R)
    (ht : ∀ x ∈ t, R ≤ x) : Disjoint p t :=
  Multiset.disjoint_left.mpr fun {x} hx hx' => (hp x hx).not_ge (ht x hx')

private theorem coeff_absent {t : Multiset ℕ} {k : ℕ} (hk : 0 < k) (ht : ∀ x ∈ t, k < x) :
    (series t).coeff k = 0 := by
  rw [series_coeff]
  suffices h : subpartitionCount t k = 0 by simp [h]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hle, he⟩ : s ≤ t ∧ s.sum = k := by simpa using hs
  have hne : s ≠ 0 := by rintro rfl; simp at he; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have := Multiset.le_sum_of_mem hx
  have := ht x (Multiset.mem_of_le hle hx)
  omega

private theorem positive_coeff {s l : Multiset ℕ} (hs : s ≤ l) : 0 < (series l).coeff s.sum := by
  rw [series_coeff, Nat.cast_pos]
  apply Finset.card_pos.mpr
  exact ⟨s, by simp [hs]⟩

private theorem ones_perfect (n : ℕ) : IsPerfectPartition n (ones n) := by
  apply isPerfectPartition_iff_existsUnique.mpr
  refine ⟨by simp, fun k hk => ⟨ones k, ⟨Multiset.replicate_mono 1 hk, by simp⟩, ?_⟩⟩
  rintro s ⟨hs, he⟩
  obtain ⟨j, -, rfl⟩ := Multiset.le_replicate_iff.mp hs
  simpa using congrArg ones (show j = k by simpa using he)

private theorem series_one (d : ℕ) : series {d} = 1 + X ^ d := by
  classical
  have he : subs {d} = {0, {d}} := by
    ext s
    simp only [Multiset.mem_toFinset, Multiset.mem_powerset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hs
      obtain ⟨j, hj, he⟩ := Multiset.le_replicate_iff.mp
        (show s ≤ Multiset.replicate 1 d by simpa using hs)
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact Or.inl (by simpa using he)
      · exact Or.inr (by simpa using he)
    · rintro (rfl | rfl) <;> simp
  rw [series, he]
  simp

-- After cancelling the initial perfect block, compare the coefficients at R and 2R.
private theorem cut_size {R T : ℕ} (hR : 1 < R) (hT : R < T) {p t : Multiset ℕ}
    (hp : IsPerfectPartition p.sum p) (hpr : ∀ x ∈ p, x < R) (htr : ∀ x ∈ t, R ≤ x)
    (h : series (p + t) = interval T * (1 + X ^ R)) :
    R ∈ t ∧ (2 ≤ t.count R → p.sum + 1 = 2 * R) := by
  let b := p.sum + 1
  have hpos : Pos t := fun x hx => lt_of_lt_of_le (by omega : 0 < R) (htr x hx)
  have e := congrArg (· * (1 - X)) h
  rw [series_add (separated hpr htr), perfect_series hp, mul_right_comm, interval_diff,
    mul_right_comm (interval T), interval_diff] at e
  have ce (k : ℕ) : (series t).coeff k - (if b ≤ k then (series t).coeff (k - b) else 0) =
      (if k = 0 then 1 else 0) + (if R = k then 1 else 0) -
      (if T = k then 1 else 0) - (if T + R = k then 1 else 0) := by
    have ek := congrArg (fun q : ℤ[X] => q.coeff k) e
    rw [sub_mul, one_mul, mul_comm (X ^ _), sub_mul, one_mul, mul_add, mul_one, ← pow_add] at ek
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_X_pow] at ek
    dsimp [b]
    split_ifs at * <;> omega
  have cz : (series t).coeff 0 = 1 := by simp [series_coeff, count_empty_sum hpos]
  have cb {k : ℕ} (hk : 0 < k) (hkr : k < R) :=
    coeff_absent hk (fun x hx => hkr.trans_le (htr x hx))
  have bpos : 0 < b := Nat.succ_pos _
  have hb : R ≤ b := by
    by_contra hn
    have ec := ce b
    rw [cb bpos (by omega), ite_eq_left le_rfl, Nat.sub_self, cz] at ec
    split_ifs at ec <;> omega
  constructor
  · by_contra hn
    have cR := coeff_absent (by omega : 0 < R) (fun x hx => lt_of_le_of_ne (htr x hx)
      (fun he => hn (he ▸ hx)))
    have ec := ce R
    rw [cR] at ec
    by_cases he : b = R
    · subst R; simp [cz, show b ≠ 0 by omega, show T ≠ b by omega, show T ≠ 0 by omega] at ec
    · split_ifs at ec <;> omega
  · intro hc
    have c2 : 0 < (series t).coeff (2 * R) := by
      simpa [two_mul, Multiset.sum_replicate] using positive_coeff
        (Multiset.le_count_iff_replicate_le.mp hc)
    have ec := ce (2 * R)
    by_contra hn
    change b ≠ 2 * R at hn
    by_cases hb' : b = R
    · have eR := ce R
      rw [hb', ite_eq_left le_rfl, Nat.sub_self, cz] at eR
      have hone : (series t).coeff R ≤ 1 := by
        rw [series_coeff, Nat.cast_le_one]
        apply Finset.card_le_one.mpr
        intro s hs u hu
        have key (s : Multiset ℕ) (hle : s ≤ t) (he : s.sum = R) : s = {R} := by
          have hsne : s ≠ 0 := by rintro rfl; simp at he; omega
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hsne
          have har := htr a (Multiset.mem_of_le hle ha)
          have hale := Multiset.le_sum_of_mem ha
          obtain rfl : a = R := by omega
          obtain ⟨v, hv⟩ := Multiset.exists_cons_of_mem ha
          rw [hv, Multiset.sum_cons] at he
          have hz : v.sum = 0 := by omega
          have hv0 : v = 0 := by
            by_contra hne
            obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
            have hx0 := Multiset.sum_eq_zero_iff.mp hz x hx
            have := hpos x (Multiset.mem_of_le hle (hv ▸ Multiset.mem_cons_of_mem hx))
            omega
          simp [hv, hv0]
        obtain ⟨hs', hes⟩ : s ≤ t ∧ s.sum = R := by simpa using hs
        obtain ⟨hu', heu⟩ : u ≤ t ∧ u.sum = R := by simpa using hu
        exact (key s hs' hes).trans (key u hu' heu).symm
      split_ifs at eR <;> omega
    · by_cases hb2 : b ≤ 2 * R
      · rw [ite_eq_left hb2, cb (k := 2 * R - b) (by omega) (by omega)] at ec
        split_ifs at ec <;> omega
      · rw [ite_eq_right hb2] at ec
        split_ifs at ec <;> omega

private abbrev fiber (R T : ℕ) : Set (List ℕ) := {a | Good a ∧ R * a.prod = T}
private abbrev tails (R T : ℕ) : Set (List ℕ) := {a | a ∈ fiber R T ∧ 2 ≤ (P a).count 1}
private abbrev once (R : ℕ) (a : List ℕ) := P a + {R}
private abbrev many (R : ℕ) (z : List ℕ × List ℕ) := P z.1 + (P z.2).map (R * ·)
private abbrev params (R T : ℕ) := (avoid (2 * R) R) ×ˢ (tails R T)

private theorem fiber_count {R T : ℕ} (hR : 0 < R) :
    (fiber R T).Finite ∧ (fiber R T).ncard = clipped T R := by
  by_cases hd : R ∣ T
  · have he : fiber R T = F (T / R) := by
      ext a
      change (Good a ∧ R * a.prod = T) ↔ Good a ∧ a.prod = T / R
      constructor
      · rintro ⟨ha, rfl⟩; simpa [Nat.mul_div_cancel_left _ hR] using ha
      · rintro ⟨ha, hp⟩; exact ⟨ha, hp ▸ Nat.mul_div_cancel' hd⟩
    simpa [he, clipped, hd] using finite_and_ncard_factorizations (T / R)
  · have he : fiber R T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun a ha => hd ⟨a.prod, ha.2.symm⟩
    simp [he, clipped, hd]

private theorem tails_count {R T : ℕ} (hR : 0 < R) (hT : R < T) :
    ((tails R T).ncard : ℤ) = (clipped T R : ℤ) - clipped T (2 * R) := by
  let H : Set (List ℕ) := {a | ¬ 2 ≤ (P a).count 1}
  have hs := Set.ncard_inter_add_ncard_sdiff_eq_ncard (fiber R T) H (fiber_count hR).1
  have hdiff : fiber R T \ H = tails R T := by
    ext a
    change (_ ∧ ¬ ¬ _) ↔ _ ∧ _
    simp only [not_not]
  have he : fiber R T ∩ H = List.cons 2 '' fiber (2 * R) T := by
    ext a
    constructor
    · rintro ⟨⟨ha, hp⟩, hm⟩
      cases a with
      | nil => simp at hp; omega
      | cons x a =>
        obtain ⟨hx, ht⟩ := good_cons.mp ha
        change ¬ 2 ≤ (P (x :: a)).count 1 at hm
        rw [count_one_perfectPartitionOfFactorization x hx] at hm
        obtain rfl : x = 2 := by omega
        refine ⟨a, ⟨ht, ?_⟩, rfl⟩
        simpa [List.prod_cons, mul_left_comm, mul_assoc] using hp
    · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
      exact ⟨⟨good_cons.mpr ⟨by decide, ha⟩, by
        simpa [List.prod_cons, mul_left_comm, mul_assoc] using hp⟩,
        by
          change ¬ 2 ≤ (P (2 :: a)).count 1
          rw [count_one_perfectPartitionOfFactorization 2 le_rfl]
          decide⟩
  rw [hdiff, he, Set.ncard_image_of_injective _ List.cons_injective,
    (fiber_count (by omega : 0 < 2 * R)).2, (fiber_count hR).2] at hs
  omega

private theorem scaled_ge {R : ℕ} {t : Multiset ℕ} (hp : Pos t) :
    ∀ x ∈ t.map (R * ·), R ≤ x := by
  rintro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  exact Nat.le_mul_of_pos_right R (hp y hy)

private theorem small_of_avoid {R : ℕ} {a : List ℕ} (ha : a ∈ avoid (2 * R) R) :
    ∀ x ∈ P a, x < R := by
  intro x hx
  have hh := part_le_half ha.1.1 hx
  rw [ha.1.2] at hh
  have hne : x ≠ R := fun eq => ha.2 (eq ▸ hx)
  omega

private theorem shape_count {R T : ℕ} (hR : 1 < R) {z : List ℕ × List ℕ} (hz : z ∈ params R T) :
    (many R z).count R = (P z.2).count 1 := by
  have hinj : Function.Injective (R * ·) := fun x y he => Nat.mul_left_cancel (by omega) he
  rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hz.1.2, zero_add]
  simpa using Multiset.count_map_eq_count' (R * ·) (P z.2) hinj 1

private theorem low_filter {p t : Multiset ℕ} {R : ℕ} (hp : ∀ x ∈ p, x < R) (ht : ∀ x ∈ t, R ≤ x) :
    (p + t).filter (· < R) = p := by
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hp, Multiset.filter_eq_nil.mpr
    (fun x hx => not_lt.mpr (ht x hx)), add_zero]

private theorem many_inj {R T : ℕ} (hR : 1 < R) : Set.InjOn (many R) (params R T) := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩ he
  have hab := low_filter (small_of_avoid ha) (scaled_ge (R := R)
    (isPerfectPartition_perfectPartitionOfFactorization _ hb.1.1).1)
  have hcd := low_filter (small_of_avoid hc) (scaled_ge (R := R)
    (isPerfectPartition_perfectPartitionOfFactorization _ hd.1.1).1)
  have hac := hab.symm.trans ((congrArg (Multiset.filter (· < R)) he).trans hcd)
  change P a + _ = P c + _ at he
  rw [hac] at he
  have hbd := Multiset.map_injective (f := (R * ·)) (fun x y h => Nat.mul_left_cancel (by omega) h)
    (add_left_cancel he)
  exact Prod.ext (perfectPartitionOfFactorization_inj ha.1.1 hc.1.1 hac)
    (perfectPartitionOfFactorization_inj hb.1.1 hd.1.1 hbd)

private theorem perfect_as {t : ℕ} {p : Multiset ℕ} (ht : 0 < t)
    (hp : IsPerfectPartition (t - 1) p) : ∃ a ∈ F t, P a = p := by
  obtain ⟨a, ha, hprod, he⟩ := exists_factorization_of_perfect _ _ hp
  exact ⟨a, ⟨ha, by omega⟩, he⟩

-- One copy of R cancels the factor (1 + X^R). With at least two copies the perfect
-- prefix has size 2R - 1; replacing it by R - 1 ones leaves a perfect partition.
private theorem shapes {R T : ℕ} (hR : 1 < R) (hT : R < T) (l : Multiset ℕ) :
    IsDoublePerfectOfOrder (R - 1) (T + R - 1) l ↔
      l ∈ once R '' avoid T R ∨ l ∈ many R '' params R T := by
  have hR0 : 0 < R := by omega
  have hT0 : 0 < T := by omega
  constructor
  · intro hl
    have hg := (double_series_iff hR0 hT hl.1 hl.2.1).mp hl
    have hlow (k : ℕ) (hk : 0 < k) (hkR : k < R) : ∃! s : Multiset ℕ, s ≤ l ∧ s.sum = k := by
      have hc := hl.2.2 k (Finset.mem_Icc.mpr ⟨hk, by omega⟩)
      rw [ite_eq_right (by omega)] at hc
      simpa [subpartitionCount, Finset.card_eq_one_iff_existsUnique] using hc
    obtain ⟨p, t, hpt, hp, hpr, htr⟩ := low_prefix 0 l (by simp [IsPerfectPartition]) (by simp)
      (by simp) hl.1 (by simpa using hlow)
    simp only [zero_add] at hpt
    subst l
    obtain ⟨hm, hsize⟩ := cut_size hR hT hp hpr htr hg
    have hm' := Multiset.mem_add.mpr (Or.inr hm : R ∈ p ∨ R ∈ t)
    have hc0 : p.count R = 0 := Multiset.count_eq_zero_of_notMem (fun h => (lt_irrefl R) (hpr R h))
    by_cases hc : t.count R = 1
    · left
      let v := (p + t).erase R
      have he : v + {R} = p + t := by
        rw [add_comm, Multiset.singleton_add]
        exact Multiset.cons_erase hm'
      have hv : R ∉ v := Multiset.count_eq_zero.mp (by simp [v, Multiset.count_erase_self, hc, hc0])
      have hdis : Disjoint v {R} := Multiset.disjoint_left.mpr
        fun {_} hx hy => hv (Multiset.mem_singleton.mp hy ▸ hx)
      rw [← he, series_add hdis, series_one] at hg
      have hn : (1 + X ^ R : ℤ[X]) ≠ 0 := by
        intro h
        have := congrArg (fun q : ℤ[X] => q.coeff 0) h
        simp [Polynomial.coeff_X_pow, show 0 ≠ R by omega] at this
      have hs := congrArg Multiset.sum he
      rw [Multiset.sum_add, Multiset.sum_singleton, hl.2.1] at hs
      have hvp := perfect_of_series (n := T - 1)
        (fun x hx => hl.1 x (Multiset.mem_of_le (Multiset.erase_le _ _) hx))
        (by omega : v.sum = T - 1)
        (by rw [show T - 1 + 1 = T by omega]; exact mul_right_cancel₀ hn hg)
      obtain ⟨a, ha, hav⟩ := perfect_as hT0 hvp
      exact ⟨a, ⟨ha, hav ▸ hv⟩, by simpa [once, hav] using he⟩
    · right
      have hc2 : 2 ≤ t.count R := by have := Multiset.count_pos.mpr hm; omega
      have hb := hsize hc2
      have hpf : IsPerfectPartition (2 * R - 1) p := by rwa [show 2 * R - 1 = p.sum by omega]
      obtain ⟨a, ha, rfl⟩ := perfect_as (by omega) hpf
      have har : a ∈ avoid (2 * R) R := ⟨ha, fun h => (lt_irrefl R) (hpr R h)⟩
      have hones : ∀ x ∈ ones (R - 1), x < R := fun _ hx => Multiset.eq_of_mem_replicate hx ▸ hR
      have hcore : series (ones (R - 1) + t) = interval T := by
        rw [series_add (separated hones htr), perfect_series (ones_perfect _),
          show R - 1 + 1 = R by omega]
        rw [series_add (separated hpr htr), perfect_series hp, hb,
          interval_twice, mul_right_comm] at hg
        apply mul_right_cancel₀ _ hg
        intro he
        have := congrArg (fun q : ℤ[X] => q.coeff 0) he
        simp [Polynomial.coeff_X_pow, show 0 ≠ R by omega] at this
      have hs := hl.2.1
      rw [Multiset.sum_add] at hs
      have hcp := perfect_of_series (n := T - 1) (l := ones (R - 1) + t) (by
        intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · rw [Multiset.eq_of_mem_replicate hx]; decide
        · have := htr x hx; omega) (by simp; omega) (by simpa [Nat.sub_add_cancel hT0] using hcore)
      obtain ⟨b, hb', he⟩ := perfect_as hT0 hcp
      cases b with
      | nil => simp [F] at hb'; omega
      | cons y b =>
        obtain ⟨hy, hbGood⟩ := good_cons.mp hb'.1
        have ht1 : t.count 1 = 0 := Multiset.count_eq_zero_of_notMem
          (fun hx => (not_le.mpr hR) (htr 1 hx))
        have hyc := congrArg (Multiset.count 1) he
        rw [count_one_perfectPartitionOfFactorization y hy, Multiset.count_add,
          Multiset.count_replicate_self, ht1, add_zero] at hyc
        have hyR : y = R := by omega
        subst y
        change ones (R - 1) + (P b).map (R * ·) = ones (R - 1) + t at he
        have hbt := add_left_cancel he
        have hfb : b ∈ fiber R T := ⟨hbGood, hb'.2⟩
        have hcount := Multiset.count_map_eq_count' (R * ·) (P b)
          (fun x y hh => Nat.mul_left_cancel hR0 hh) 1
        simp only [mul_one, hbt] at hcount
        have htb : 2 ≤ (P b).count 1 := by omega
        exact ⟨(a, b), ⟨har, hfb, htb⟩, by simp [many, hbt]⟩
  · rintro (⟨a, ⟨ha, hm⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
    · have hp := isPerfectPartition_perfectPartitionOfFactorization a ha.1
      rw [ha.2] at hp
      have hdis : Disjoint (P a) {R} := Multiset.disjoint_left.mpr
        fun {_} hx hy => hm (Multiset.mem_singleton.mp hy ▸ hx)
      apply (double_series_iff hR0 hT (l := once R a) (by
        intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact hp.1 x hx
        · exact Multiset.mem_singleton.mp hx ▸ hR0) (by
          change (P a + {R}).sum = _
          rw [Multiset.sum_add, Multiset.sum_singleton, hp.2.1]; omega)).mpr
      rw [series_add hdis, series_one, perfect_series hp, Nat.sub_add_cancel hT0]
    · have hp := isPerfectPartition_perfectPartitionOfFactorization a ha.1.1
      rw [ha.1.2] at hp
      have hbc := good_cons.mpr ⟨hR, hb.1.1⟩
      have hc := isPerfectPartition_perfectPartitionOfFactorization (R :: b) hbc
      rw [show (R :: b).prod = T from hb.1.2] at hc
      let v := (P b).map (R * ·)
      have hv : ∀ x ∈ v, R ≤ x := scaled_ge
        (isPerfectPartition_perfectPartitionOfFactorization _ hb.1.1).1
      have ho : ∀ x ∈ ones (R - 1), x < R := fun _ hx => Multiset.eq_of_mem_replicate hx ▸ hR
      change IsPerfectPartition (T - 1) (ones (R - 1) + v) at hc
      have hs := hc.2.1
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      apply (double_series_iff hR0 hT (l := P a + v) (by
        intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact hp.1 x hx
        · exact hR0.trans_le (hv x hx)) (by rw [Multiset.sum_add, hp.2.1]; omega)).mpr
      have he := perfect_series hc
      rw [series_add (separated ho hv), perfect_series (ones_perfect _),
        Nat.sub_add_cancel hR0, Nat.sub_add_cancel hT0] at he
      rw [series_add (separated (small_of_avoid ha) hv), perfect_series hp,
        Nat.sub_add_cancel (by omega : 1 ≤ 2 * R), interval_twice, mul_right_comm, he]

private theorem singleton_param {R : ℕ} (hR : 1 < R) : [2 * R] ∈ avoid (2 * R) R := by
  refine ⟨⟨by simpa [Good] using (show 2 ≤ 2 * R by omega), by simp⟩, ?_⟩
  simp [perfectPartitionOfFactorization, Multiset.mem_replicate, show R ≠ 1 by omega]

private theorem once_typeA {R T : ℕ} (hR : 1 < R) (hT : R < T) {a : List ℕ}
    (ha : a ∈ avoid T R) : IsTypeADoublePerfect (R - 1) (T + R - 1) (once R a) := by
  refine ⟨(shapes hR hT _).mpr (Or.inl ⟨a, ha, rfl⟩), P a, ?_, Or.inr ?_⟩
  · simpa [ha.1.2, show T + R - 1 - (R - 1) - 1 = T - 1 by omega] using
      isPerfectPartition_perfectPartitionOfFactorization _ ha.1.1
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ R)]

-- In the repeated-part family, Type A is precisely the all-ones initial block.
private theorem many_typeA {R T : ℕ} (hR : 1 < R) (hT : R < T) {a b : List ℕ}
    (hz : (a, b) ∈ params R T) :
    IsTypeADoublePerfect (R - 1) (T + R - 1) (many R (a, b)) ↔ a = [2 * R] := by
  have hv := scaled_ge (R := R) (isPerfectPartition_perfectPartitionOfFactorization b hz.2.1.1).1
  have hcount := shape_count hR hz
  have htwo := hz.2.2
  have hRR : R - 1 + 1 = R := by omega
  constructor
  · intro hl
    have hw := (isTypeADoublePerfect_iff (R - 1) (T + R - 1) (by omega) (by omega) _).mp hl
    rw [hRR] at hw
    obtain ⟨p, -, ⟨hc, he⟩ | ⟨-, hn, he⟩⟩ := hw
    · have hone := congrArg (Multiset.count 1) he
      have hzero := Multiset.count_eq_zero_of_notMem (show 1 ∉ (P b).map (R * ·) from
        fun hx => (not_le.mpr hR) (hv 1 hx))
      change (P a + (P b).map (R * ·)).count 1 = _ at hone
      rw [Multiset.count_add, hzero, Multiset.count_add, hc, Multiset.count_replicate_self] at hone
      have ha := hz.1.1
      cases a with
      | nil => simp [perfectPartitionOfFactorization] at hone; omega
      | cons x a =>
        obtain ⟨hx, hg⟩ := good_cons.mp ha.1
        rw [count_one_perfectPartitionOfFactorization x hx] at hone
        obtain rfl : x = 2 * R := by omega
        suffices a = [] by simp [this]
        by_contra hne
        have := two_le_prod hg hne
        have hm := Nat.mul_le_mul_left (2 * R) this
        have eq : (2 * R) * a.prod = 2 * R := ha.2
        omega
    · have hn' := Multiset.count_eq_zero_of_notMem hn
      rw [he, Multiset.count_add, hn', Multiset.count_singleton_self] at hcount
      omega
  · rintro rfl
    refine ⟨(shapes hR hT _).mpr (Or.inr ⟨_, hz, rfl⟩), P (R :: b), ?_, Or.inl ?_⟩
    · have hp := isPerfectPartition_perfectPartitionOfFactorization (R :: b)
        (good_cons.mpr ⟨hR, hz.2.1.1⟩)
      simpa [show (R :: b).prod = T from hz.2.1.2, show T + R - 1 - (R - 1) - 1 = T - 1 by omega]
        using hp
    · rw [hRR]
      simp only [many, perfectPartitionOfFactorization, Multiset.map_zero, add_zero]
      rw [show 2 * R - 1 = (R - 1) + R by omega, Multiset.replicate_add, add_right_comm]

private theorem avoid_fin (t r : ℕ) : (avoid t r).Finite :=
  (finite_and_ncard_factorizations t).1.subset fun _ h => h.1

private theorem tails_fin {R T : ℕ} (hR : 0 < R) : (tails R T).Finite :=
  (fiber_count hR).1.subset fun _ h => h.1

private abbrev A (R T : ℕ) : Set (Multiset ℕ) := {l | IsTypeADoublePerfect (R - 1) (T + R - 1) l}
private abbrev B (R T : ℕ) : Set (Multiset ℕ) :=
  {l | IsDoublePerfectOfOrder (R - 1) (T + R - 1) l ∧ ¬ IsTypeADoublePerfect (R - 1) (T + R - 1) l}

private theorem typeA_count {R T : ℕ} (hR : 1 < R) (hT : R < T) :
    (A R T).Finite ∧ (A R T).ncard = (avoid T R).ncard + (tails R T).ncard := by
  let S := ({[2 * R]} : Set (List ℕ)) ×ˢ tails R T
  have hsub : S ⊆ params R T := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨(Set.mem_singleton_iff.mp ha) ▸ singleton_param hR, hb⟩
  have he : A R T = once R '' avoid T R ∪ many R '' S := by
    ext l
    constructor
    · intro hl
      rcases (shapes hR hT l).mp hl.1 with h | ⟨⟨a, b⟩, hz, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨(a, b), ⟨(many_typeA hR hT hz).mp hl, hz.2⟩, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨⟨a, b⟩, hz, rfl⟩)
      · exact once_typeA hR hT ha
      · exact (many_typeA hR hT (hsub hz)).mpr hz.1
  have hd : Disjoint (once R '' avoid T R) (many R '' S) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨⟨b, c⟩, hz, he⟩
    have hh := shape_count hR (hsub hz)
    rw [he] at hh
    have hone : 1 = (P c).count 1 := by
      simpa [once, Multiset.count_eq_zero_of_notMem ha.2] using hh
    have htwo : 2 ≤ (P c).count 1 := (hsub hz).2.2
    omega
  have hfin := (tails_fin (T := T) (by omega : 0 < R))
  have hsfin : S.Finite := (Set.finite_singleton _).prod hfin
  have hi : Set.InjOn (once R) (avoid T R) := fun _ ha _ hb he =>
    perfectPartitionOfFactorization_inj ha.1.1 hb.1.1 (add_right_cancel he)
  rw [he]
  refine ⟨((avoid_fin T R).image _).union (hsfin.image _), ?_⟩
  rw [Set.ncard_union_eq hd ((avoid_fin T R).image _) (hsfin.image _), hi.ncard_image,
    ((many_inj hR).mono hsub).ncard_image, Set.ncard_prod]
  simp

private theorem typeB_count {R T : ℕ} (hR : 1 < R) (hT : R < T) :
    (B R T).Finite ∧ ((B R T).ncard : ℤ)
      = ((avoid (2 * R) R).ncard - 1 : ℤ) * (tails R T).ncard := by
  let C := avoid (2 * R) R \ {[2 * R]}
  have hsub : C ×ˢ tails R T ⊆ params R T := fun _ hz => ⟨hz.1.1, hz.2⟩
  have he : B R T = many R '' (C ×ˢ tails R T) := by
    ext l
    constructor
    · rintro ⟨hl, hn⟩
      rcases (shapes hR hT l).mp hl with ⟨a, ha, rfl⟩ | ⟨⟨a, b⟩, hz, rfl⟩
      · exact (hn (once_typeA hR hT ha)).elim
      · exact ⟨(a, b), ⟨⟨hz.1, fun hh => hn ((many_typeA hR hT hz).mpr hh)⟩, hz.2⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hz, rfl⟩
      exact ⟨(shapes hR hT _).mpr (Or.inr ⟨_, hsub hz, rfl⟩),
        fun h => hz.1.2 ((many_typeA hR hT (hsub hz)).mp h)⟩
  have splits := Set.ncard_inter_add_ncard_sdiff_eq_ncard (avoid (2 * R) R)
    {[2 * R]} (avoid_fin _ _)
  rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (singleton_param hR)),
    Set.ncard_singleton] at splits
  change 1 + C.ncard = _ at splits
  have hcast : (C.ncard : ℤ) = (avoid (2 * R) R).ncard - 1 := by omega
  rw [he]
  refine ⟨(((avoid_fin _ _).sdiff).prod (tails_fin (by omega : 0 < R))).image _, ?_⟩
  rw [((many_inj hR).mono hsub).ncard_image, Set.ncard_prod, Nat.cast_mul, hcast]

private theorem total_count {R T : ℕ} (hR : 1 < R) (hT : R < T) :
    ({l | IsDoublePerfectOfOrder (R - 1) (T + R - 1) l}.ncard : ℤ) =
      (f T : ℤ) + (f (2 * R) - 2 * (f R : ℤ)) * clipped T R -
        (f (2 * R) - (f R : ℤ)) * clipped T (2 * R) := by
  have hA := typeA_count hR hT
  have hB := typeB_count hR hT
  have hsplit : {l | IsDoublePerfectOfOrder (R - 1) (T + R - 1) l} = A R T ∪ B R T := by
    ext l
    constructor
    · intro h; by_cases hh : l ∈ A R T
      · exact Or.inl hh
      · exact Or.inr ⟨h, hh⟩
    · rintro (h | h) <;> exact h.1
  have hd : Disjoint (A R T) (B R T) := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
  rw [hsplit, Set.ncard_union_eq hd hA.1 hB.1, Nat.cast_add, hB.2, hA.2, Nat.cast_add,
    avoid_card (by omega) hT, avoid_card (by omega) (by omega : R < 2 * R),
    tails_count (by omega) hT]
  have htwo : clipped (2 * R) R = 1 := by
    rw [clipped, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega : 0 < R)]
    decide
  rw [htwo]
  push_cast
  ring

private theorem mod_cases {R T : ℕ} (hR : 0 < R) :
    (2 * R ∣ T ↔ (T + R - 1) % (2 * R) = R - 1) ∧
    (R ∣ T ↔ (T + R - 1) % (2 * R) = R - 1 ∨ (T + R - 1) % (2 * R) = 2 * R - 1) := by
  have h := Nat.mod_add_div (T + R - 1) (2 * R)
  have shift (k : ℕ) (s : ℕ) (hs : s < 2 * R) : (s + (2 * R) * k) % (2 * R) = s := by
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  constructor
  · constructor
    · rintro ⟨k, rfl⟩
      rw [show (2 * R) * k + R - 1 = (R - 1) + (2 * R) * k by omega, shift _ _ (by omega)]
    · intro he; exact ⟨(T + R - 1) / (2 * R), by omega⟩
  · constructor
    · rintro ⟨k, rfl⟩
      have hk' : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
      rcases hk' with he | he
      · left
        have he' : R * k = (2 * R) * (k / 2) := by
          conv_lhs => rw [he]
          ring
        rw [he', show (2 * R) * (k / 2) + R - 1 = (R - 1) + (2 * R) * (k / 2) by omega,
          shift _ _ (by omega)]
      · right
        have he' : R * k = (2 * R) * (k / 2) + R := by
          conv_lhs => rw [he]
          ring
        rw [he', show (2 * R) * (k / 2) + R + R - 1 = (2 * R - 1) + (2 * R) * (k / 2) by omega,
          shift _ _ (by omega)]
    · rintro (he | he)
      · refine ⟨2 * ((T + R - 1) / (2 * R)), ?_⟩
        rw [← mul_assoc, mul_comm R 2]; omega
      · refine ⟨2 * ((T + R - 1) / (2 * R)) + 1, ?_⟩
        rw [mul_add, mul_one, ← mul_assoc, mul_comm R 2]; omega

/-- **Number of double-perfect partitions of higher order.** Let $f(m)$ be the number of ordered
factorizations of $m$ into factors greater than $1$. Let $r \ge 1$ and $N \ge 2(r+1)$
(equivalently $1 \le r \le \lfloor (N-2)/2 \rfloor$), put $M = 2(r+1)$, and let $u_r(N)$ be the
number of double-perfect partitions of $N$ of order $r$. Then $u_r(N)$ equals
$f(N-r) + (f(M) - 2f(r+1)) f((N-r)/(r+1)) - (f(M) - f(r+1)) f((N-r)/M)$ if $N \equiv r \pmod M$,
$f(N-r) + (f(M) - 2f(r+1)) f((N-r)/(r+1))$ if $N \equiv -1 \pmod M$, and $f(N-r)$ otherwise.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 7, display (28) (`integers-2025-A109-thm-7`). -/
public theorem doublePerfectOfOrder_ncard (r N : ℕ) (hr : 1 ≤ r)
    (hN : 2 * (r + 1) ≤ N) :
    ({l | IsDoublePerfectOfOrder r N l}.ncard : ℤ) =
      if N % (2 * (r + 1)) = r then
        (orderedFactorizationCount (N - r) : ℤ) +
          ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 2 * orderedFactorizationCount (r + 1)) *
            orderedFactorizationCount ((N - r) / (r + 1)) -
          ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - orderedFactorizationCount (r + 1)) *
            orderedFactorizationCount ((N - r) / (2 * (r + 1)))
      else if N % (2 * (r + 1)) = 2 * (r + 1) - 1 then
        (orderedFactorizationCount (N - r) : ℤ) +
          ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 2 * orderedFactorizationCount (r + 1)) *
            orderedFactorizationCount ((N - r) / (r + 1))
      else orderedFactorizationCount (N - r) := by
  have h := total_count (T := N - r) (by omega : 1 < r + 1) (by omega)
  have hm := mod_cases (T := N - r) (by omega : 0 < r + 1)
  simp only [Nat.add_sub_cancel, show N - r + (r + 1) - 1 = N by omega] at h hm
  rw [h]
  by_cases h₁ : N % (2 * (r + 1)) = r
  · rw [ite_eq_left h₁, clipped, ite_eq_left (hm.2.mpr (Or.inl h₁)), clipped,
      ite_eq_left (hm.1.mpr h₁)]
  · rw [ite_eq_right h₁, clipped, clipped, ite_eq_right (fun hd => h₁ (hm.1.mp hd))]
    by_cases h₂ : N % (2 * (r + 1)) = 2 * (r + 1) - 1
    · simp [h₂, hm.2.mpr (Or.inr h₂)]
    · simp [h₂, show ¬ r + 1 ∣ N - r from fun hd => (hm.2.mp hd).elim h₁ h₂]

end MetaMathlibExt
