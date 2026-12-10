/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.SpoofLehmerFactorization
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.SpoofLehmerFactorizationSpoofLehmerBaseNotModEqOnePrime
import MathlibExt.NumberTheory.SpoofLehmerFactorizationSpoofLehmerLowerLeLeUpper

/-!
# Counts of solutions of the Lehmer equation

A search over sorted prefixes and the odd/even partition certify the complete table of
solutions with two through six entries. The total, odd, and even multiset cardinalities
are computed from this table.

Source: Grant Molnar and Guntas Singh, *Spoof Lehmer Factorizations*, INTEGERS 26 (2026),
Article A33, Theorem 2.
-/

namespace MetaMathlibExt

private theorem suffix_product_bound (a : ℕ) (ha : 2 ≤ a) (t : List ℕ)
    (ht : ∀ b ∈ t, a ≤ b) :
    (a : ℤ) * ((t.map (fun b : ℕ => (b : ℤ))).prod -
      (t.map (fun b : ℕ => (b : ℤ) - 1)).prod) ≤
      (t.length : ℤ) * (t.map (fun b : ℕ => (b : ℤ))).prod := by
  induction t with
  | nil => simp
  | cons b t ih =>
    have hab : a ≤ b := ht b (by simp)
    have hbt : (a : ℤ) ≤ b := by exact_mod_cast hab
    have hb : (2 : ℤ) ≤ b := by exact_mod_cast ha.trans hab
    have htail : ∀ c ∈ t, a ≤ c := fun c hc => ht c (by simp [hc])
    have hc : 0 ≤ (t.map (fun c : ℕ => (c : ℤ))).prod := by
      apply List.prod_nonneg
      intro c hc
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
      exact Nat.cast_nonneg d
    have hstep := mul_le_mul_of_nonneg_left (ih htail) (by omega : 0 ≤ (b : ℤ) - 1)
    have hbase := mul_le_mul_of_nonneg_right hbt hc
    have hlen := mul_nonneg (Nat.cast_nonneg (α := ℤ) t.length) hc
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem suffix_gap (p q : ℤ) (hp : 2 ≤ p) (t : List ℕ) (hne : t ≠ [])
    (ht : ∀ a ∈ t, 2 ≤ a)
    (heq : q * (t.map (fun a : ℕ => (a : ℤ) - 1)).prod =
      p * (t.map (fun a : ℕ => (a : ℤ))).prod - 1) : p < q := by
  have hd : 0 < (t.map (fun a : ℕ => (a : ℤ) - 1)).prod := by
    apply List.prod_pos
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast ht b hb
    omega
  have hlt := List.prod_map_lt_prod_map hne
    (fun a : ℕ => (a : ℤ) - 1) (fun a : ℕ => (a : ℤ))
    (by
      intro a ha
      have ha2 : (2 : ℤ) ≤ a := by exact_mod_cast ht a ha
      omega)
    (by intro a _; omega)
  by_contra h
  have hqp : q ≤ p := by omega
  have hm := mul_le_mul_of_nonneg_right hqp hd.le
  have hdiff : 1 ≤ (t.map (fun a : ℕ => (a : ℤ))).prod -
      (t.map (fun a : ℕ => (a : ℤ) - 1)).prod := by omega
  have hh := mul_le_mul_of_nonneg_left hdiff (by omega : 0 ≤ p)
  nlinarith

private theorem suffix_next_bound (p q : ℤ) (hp : 0 < p) (hq : p < q)
    (a : ℕ) (ha : 2 ≤ a) (t : List ℕ) (ht : ∀ b ∈ a :: t, a ≤ b)
    (heq : q * ((a :: t).map (fun b : ℕ => (b : ℤ) - 1)).prod =
      p * ((a :: t).map (fun b : ℕ => (b : ℤ))).prod - 1) :
    (a : ℤ) * (q - p) ≤ ((a :: t).length : ℤ) * q := by
  have hb := mul_le_mul_of_nonneg_left (suffix_product_bound a ha (a :: t) ht) hp.le
  have hd : 0 < ((a :: t).map (fun b : ℕ => (b : ℤ) - 1)).prod := by
    apply List.prod_pos
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have hc2 : (2 : ℤ) ≤ c := by exact_mod_cast ha.trans (ht c hc)
    omega
  by_cases ham : (a : ℤ) < (a :: t).length
  · have h1 := mul_le_mul_of_nonneg_right ham.le (by omega : 0 ≤ q)
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℤ) a) hp.le
    nlinarith
  · have ham' : ((a :: t).length : ℤ) ≤ a := by omega
    by_contra h
    have hdiff : ((a :: t).length : ℤ) * q + 1 ≤ (a : ℤ) * (q - p) := by omega
    have hprod := mul_le_mul_of_nonneg_right hdiff hd.le
    nlinarith [mul_nonneg (by omega : 0 ≤ ((a : ℤ) - (a :: t).length))
      (by omega : 0 ≤ ((a :: t).map (fun b : ℕ => (b : ℤ) - 1)).prod)]

private def search (p q lo : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 =>
    if p < q then
      if n = 0 then
        let a := (q - 1) / (q - p)
        if (q - 1) % (q - p) = 0 ∧ lo ≤ a then [[a]] else []
      else
        ((List.range' lo (((n + 1) * q / (q - p) + 1) - lo)).flatMap fun a =>
          (search (p * a) (q * (a - 1)) a n).map (a :: ·))
    else []


private theorem search_gap (p q lo n : ℕ) (l : List ℕ) (h : l ∈ search p q lo n) :
    p < q := by
  cases n with
  | zero => simp [search] at h
  | succ n =>
    by_contra hpq
    simp [search, hpq] at h

private theorem search_sound (n p q lo : ℕ) (l : List ℕ) (hp : 0 < p) (hlo : 2 ≤ lo)
    (hmem : l ∈ search p q lo n) :
    l.length = n ∧ l.Pairwise (· ≤ ·) ∧ (∀ a ∈ l, lo ≤ a) ∧
      (q : ℤ) * (l.map (fun a : ℕ => (a : ℤ) - 1)).prod =
        (p : ℤ) * (l.map (fun a : ℕ => (a : ℤ))).prod - 1 := by
  induction n generalizing p q lo l with
  | zero => simp [search] at hmem
  | succ n ih =>
    have hqp := search_gap p q lo (n + 1) l hmem
    cases n with
    | zero =>
      simp only [search, ite_eq_left hqp, ite_true] at hmem
      split_ifs at hmem with htest
      · obtain rfl := List.mem_singleton.mp hmem
        have hm : (q - 1) / (q - p) * (q - p) = q - 1 :=
          Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero htest.1)
        have hq1 : 1 ≤ q := by omega
        have hmZ : (((q - 1) / (q - p) : ℕ) : ℤ) * ((q : ℤ) - p) = (q : ℤ) - 1 := by
          simpa only [Nat.cast_mul, Nat.cast_sub hqp.le,
            Nat.cast_sub hq1, Nat.cast_one] using congrArg (fun z : ℕ => (z : ℤ)) hm
        refine ⟨by simp, by simp, by simpa using htest.2, ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        nlinarith
      · simp at hmem
    | succ n =>
      simp only [search, ite_eq_left hqp, Nat.succ_ne_zero, ite_false,
        List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨a, ha, t, ht, rfl⟩ := hmem
      have hloa : lo ≤ a := (List.mem_range'_1.mp ha).1
      have ha2 : 2 ≤ a := hlo.trans hloa
      obtain ⟨hlen, hsort, hmin, heq⟩ := ih (p * a) (q * (a - 1)) a t
        (Nat.mul_pos hp (by omega)) ha2 ht
      refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨hmin, hsort⟩, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hloa
        · exact hloa.trans (hmin b hb)
      · simp only [List.map_cons, List.prod_cons]
        have ha1 : 1 ≤ a := by omega
        simp only [Nat.cast_mul, Nat.cast_sub ha1, Nat.cast_one] at heq
        nlinarith

private theorem search_complete (n p q lo : ℕ) (l : List ℕ) (hp : 0 < p) (hlo : 2 ≤ lo)
    (hqp : p < q) (hlen : l.length = n) (hsort : l.Pairwise (· ≤ ·))
    (hmin : ∀ a ∈ l, lo ≤ a)
    (heq : (q : ℤ) * (l.map (fun a : ℕ => (a : ℤ) - 1)).prod =
      (p : ℤ) * (l.map (fun a : ℕ => (a : ℤ))).prod - 1) :
    l ∈ search p q lo n := by
  induction n generalizing p q lo l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp hlen
    subst l
    simp only [List.map_nil, List.prod_nil, mul_one] at heq
    have hpqZ : (p : ℤ) < q := by exact_mod_cast hqp
    omega
  | succ n ih =>
    cases l with
    | nil => simp at hlen
    | cons a t =>
      have hloa : lo ≤ a := hmin a (by simp)
      have ha2 : 2 ≤ a := hlo.trans hloa
      have hsort' := List.pairwise_cons.mp hsort
      have hlen' : t.length = n := by simpa using hlen
      cases n with
      | zero =>
        have ht : t = [] := List.length_eq_zero_iff.mp hlen'
        subst t
        have hmZ : (a : ℤ) * ((q : ℤ) - p) = (q : ℤ) - 1 := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heq
          nlinarith
        have hq1 : 1 ≤ q := by omega
        have hm : a * (q - p) = q - 1 := by
          have hc : ((a * (q - p) : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) := by
            simpa only [Nat.cast_mul, Nat.cast_sub hqp.le,
              Nat.cast_sub hq1, Nat.cast_one] using hmZ
          exact_mod_cast hc
        have hdiv : (q - 1) / (q - p) = a := by
          rw [← hm, Nat.mul_div_cancel a (Nat.sub_pos_of_lt hqp)]
        have hmod : (q - 1) % (q - p) = 0 := by rw [← hm]; simp
        simp [search, hqp, hdiv, hmod, hloa]
      | succ n =>
        have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
        have hqpZ : (p : ℤ) < q := by exact_mod_cast hqp
        have hboundZ := suffix_next_bound p q hpZ hqpZ a ha2 t
          (by
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact le_rfl
            · exact hsort'.1 b hb) heq
        have hbound : a * (q - p) ≤ (n + 2) * q := by
          have hz : (a : ℤ) * ((q : ℤ) - p) ≤ ((n + 2 : ℕ) : ℤ) * q := by
            simpa only [hlen] using hboundZ
          have hc : ((a * (q - p) : ℕ) : ℤ) ≤ (((n + 2) * q : ℕ) : ℤ) := by
            simpa only [Nat.cast_mul, Nat.cast_sub hqp.le] using hz
          exact_mod_cast hc
        have hupper : a ≤ (n + 2) * q / (q - p) :=
          (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hqp)).mpr hbound
        have hrange : a ∈ List.range' lo ((n + 2) * q / (q - p) + 1 - lo) := by
          apply List.mem_range'_1.mpr
          omega
        have ha1 : 1 ≤ a := by omega
        have hchild : (q * (a - 1) : ℕ) * (t.map (fun b : ℕ => (b : ℤ) - 1)).prod =
            (p * a : ℕ) * (t.map (fun b : ℕ => (b : ℤ))).prod - 1 := by
          simp only [List.map_cons, List.prod_cons] at heq
          simp only [Nat.cast_mul, Nat.cast_sub ha1, Nat.cast_one]
          nlinarith
        have hchildgap : p * a < q * (a - 1) := by
          have hpa : (2 : ℤ) ≤ (p * a : ℕ) := by exact_mod_cast (by nlinarith : 2 ≤ p * a)
          have hne : t ≠ [] := by intro ht; simp [ht] at hlen'
          exact_mod_cast suffix_gap (p * a : ℕ) (q * (a - 1) : ℕ) hpa t hne
            (fun b hb => ha2.trans (hsort'.1 b hb)) hchild
        have htail := ih (p * a) (q * (a - 1)) a t (Nat.mul_pos hp (by omega))
          ha2 hchildgap hlen' hsort'.2 hsort'.1 hchild
        simp only [search, ite_eq_left hqp, Nat.succ_ne_zero, ite_false,
          List.mem_flatMap, List.mem_map]
        exact ⟨a, hrange, t, htail, rfl⟩

private def solutionLists : List (List ℕ) :=
  (List.range' 2 5).flatMap fun r =>
    (List.range' 2 (2 ^ r - 2)).flatMap fun k => search 1 k 2 r

private def solutionMultisets : Finset (Multiset ℕ) :=
  (List.map (fun l : List ℕ => (l : Multiset ℕ)) solutionLists).toFinset

private theorem mem_solutionMultisets (x : Multiset ℕ) :
    x ∈ solutionMultisets ↔
      2 ≤ x.card ∧ x.card ≤ 6 ∧ IsLehmerEquationSolution x := by
  constructor
  · intro hx
    simp only [solutionMultisets, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    change l ∈ (List.range' 2 5).flatMap (fun r =>
      (List.range' 2 (2 ^ r - 2)).flatMap (fun k => search 1 k 2 r)) at hl
    obtain ⟨r, hr, hrl⟩ := List.mem_flatMap.mp hl
    obtain ⟨k, hk, hl⟩ := List.mem_flatMap.mp hrl
    have hrange := List.mem_range'_1.mp hr
    have hkrange := List.mem_range'_1.mp hk
    obtain ⟨hlen, _, hmin, heq⟩ := search_sound r 1 k 2 l (by decide) (by decide) hl
    refine ⟨by simpa only [Multiset.coe_card, hlen] using hrange.1, ?_, ?_⟩
    · simp only [Multiset.coe_card, hlen]
      omega
    · have hkpos : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
      refine ⟨fun a ha => hmin a (Multiset.mem_coe.mp ha), k, hkpos, ?_⟩
      simpa only [Multiset.map_coe, Multiset.prod_coe, Nat.cast_one, one_mul] using heq
  · rintro ⟨hr, hr6, h2, k, hk, heq⟩
    let l := x.sort (· ≤ ·)
    have hl : (l : Multiset ℕ) = x := Multiset.sort_eq x (· ≤ ·)
    have hlen : l.length = x.card := Multiset.length_sort (· ≤ ·)
    have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort x (· ≤ ·)
    have hmin : ∀ a ∈ l, 2 ≤ a := by
      intro a ha
      exact h2 a (by simpa only [← hl] using Multiset.mem_coe.mpr ha)
    have hspoof : IsSpoofLehmer k (spoofOfBases x) ∧ ¬ IsTrivialSpoof (spoofOfBases x) := by
      apply (isSpoofLehmer_nontrivial_iff_of_exponents_eq_one (spoofOfBases x) k
        (by simp [spoofOfBases])).mpr
      simpa [spoofOfBases, Multiset.map_map, Function.comp_def] using
        (show 2 ≤ x.card ∧ (∀ a ∈ x, 2 ≤ a) ∧
          k * (x.map (fun a : ℕ => (a : ℤ) - 1)).prod =
            (x.map (fun a : ℕ => (a : ℤ))).prod - 1 from ⟨hr, h2, heq⟩)
    have hb := spoofLehmer_lower_le_le_upper l hsort k
      (by simpa only [hl] using hspoof.1) (by simpa only [hl] using hspoof.2)
    have hkNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
    have hknZ : (1 : ℤ) < (k.toNat : ℤ) := by simpa only [hkNat] using hb.2.1
    have hkn : 1 < k.toNat := by exact_mod_cast hknZ
    have hku : k.toNat ≤ 2 ^ l.length - 1 := by
      have hpow : (1 : ℕ) ≤ 2 ^ l.length := one_le_pow₀ (by decide)
      have hz : (k.toNat : ℤ) ≤ ((2 ^ l.length - 1 : ℕ) : ℤ) := by
        simpa only [hkNat, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one] using hb.2.2
      exact_mod_cast hz
    have hEq : (k.toNat : ℤ) * (l.map (fun a : ℕ => (a : ℤ) - 1)).prod =
        (1 : ℤ) * (l.map (fun a : ℕ => (a : ℤ))).prod - 1 := by
      simpa only [hkNat, ← hl, Multiset.map_coe, Multiset.prod_coe, one_mul] using heq
    have hs := search_complete l.length 1 k.toNat 2 l (by decide) (by decide) hkn
      rfl hsort hmin hEq
    have hrange : l.length ∈ List.range' 2 5 := List.mem_range'_1.mpr (by omega)
    have hkrange : k.toNat ∈ List.range' 2 (2 ^ l.length - 2) := by
      apply List.mem_range'_1.mpr
      omega
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨l, ?_, hl⟩
    change l ∈ (List.range' 2 5).flatMap (fun r =>
      (List.range' 2 (2 ^ r - 2)).flatMap (fun k => search 1 k 2 r))
    exact List.mem_flatMap.mpr ⟨l.length, hrange,
      List.mem_flatMap.mpr ⟨k.toNat, hkrange, hs⟩⟩

private def evaluatedSolutions : List (List ℕ) := [
  [3, 3],
  [2, 2],
  [3, 5, 15],
  [2, 4, 8],
  [2, 2, 4],
  [2, 2, 2],
  [3, 5, 17, 255],
  [2, 4, 10, 80],
  [2, 2, 6, 24],
  [3, 3, 3, 3],
  [2, 2, 4, 4],
  [2, 2, 2, 8],
  [2, 2, 2, 2],
  [3, 5, 17, 257, 65535],
  [3, 5, 17, 285, 2507],
  [5, 5, 5, 43, 5375],
  [5, 5, 9, 9, 89],
  [2, 4, 10, 82, 6560],
  [2, 4, 10, 92, 670],
  [2, 4, 10, 100, 422],
  [2, 4, 10, 112, 290],
  [2, 2, 6, 26, 624],
  [2, 2, 8, 12, 384],
  [2, 2, 2, 10, 80],
  [2, 2, 2, 4, 32],
  [2, 2, 2, 2, 16],
  [2, 2, 2, 2, 6],
  [2, 2, 2, 2, 4],
  [2, 2, 2, 2, 2],
  [3, 5, 17, 257, 65537, 4294967295],
  [3, 5, 17, 257, 65555, 226112997],
  [3, 5, 17, 257, 65717, 23794275],
  [3, 5, 17, 257, 68975, 1314417],
  [3, 5, 17, 353, 929, 83623935],
  [3, 5, 17, 377, 1217, 2295],
  [3, 5, 17, 395, 1059, 2303],
  [3, 5, 33, 53, 69, 8343],
  [3, 9, 9, 23, 131, 732159],
  [5, 5, 5, 43, 5377, 28901375],
  [5, 5, 5, 43, 5387, 2632285],
  [5, 5, 5, 43, 5407, 937505],
  [5, 5, 5, 43, 5477, 291475],
  [5, 5, 5, 43, 5717, 90115],
  [5, 5, 5, 43, 6215, 39817],
  [5, 5, 5, 43, 6487, 31385],
  [5, 5, 5, 43, 8507, 14605],
  [5, 5, 5, 45, 807, 267023],
  [5, 5, 5, 47, 453, 2661375],
  [5, 5, 5, 47, 457, 50659],
  [5, 5, 5, 65, 129, 2325],
  [5, 7, 7, 7, 133, 228095],
  [2, 4, 10, 82, 6562, 43046720],
  [2, 4, 10, 82, 12440, 13882],
  [2, 4, 10, 88, 1120, 9944],
  [2, 4, 26, 26, 26, 8272],
  [2, 8, 8, 8, 206, 210944],
  [3, 3, 5, 5, 9, 89],
  [2, 2, 6, 26, 626, 390624],
  [2, 2, 6, 42, 62, 2156],
  [2, 2, 8, 12, 386, 148224],
  [2, 2, 8, 12, 404, 8166],
  [2, 2, 8, 12, 416, 5154],
  [2, 2, 8, 12, 636, 974],
  [2, 2, 12, 14, 18, 206],
  [2, 2, 2, 10, 82, 6560],
  [2, 2, 2, 10, 92, 670],
  [2, 2, 2, 10, 100, 422],
  [2, 2, 2, 10, 112, 290],
  [2, 2, 2, 4, 34, 1088],
  [2, 2, 2, 4, 38, 244],
  [2, 2, 2, 6, 8, 384],
  [2, 2, 2, 4, 8, 16],
  [2, 2, 2, 2, 18, 288],
  [2, 2, 2, 2, 6, 6],
  [2, 2, 2, 2, 2, 32],
  [2, 2, 2, 2, 2, 2]]

private theorem solution_uniform (x : Multiset ℕ) (hr : 2 ≤ x.card)
    (hx : IsLehmerEquationSolution x) : (∀ a ∈ x, Odd a) ∨ ∀ a ∈ x, Even a := by
  obtain ⟨h2, k, _, heq⟩ := hx
  have hspoof : IsSpoofLehmer k (spoofOfBases x) ∧ ¬ IsTrivialSpoof (spoofOfBases x) := by
    apply (isSpoofLehmer_nontrivial_iff_of_exponents_eq_one (spoofOfBases x) k
      (by simp [spoofOfBases])).mpr
    simpa [spoofOfBases, Multiset.map_map, Function.comp_def] using
      (show 2 ≤ x.card ∧ (∀ a ∈ x, 2 ≤ a) ∧
        k * (x.map (fun a : ℕ => (a : ℤ) - 1)).prod =
          (x.map (fun a : ℕ => (a : ℤ))).prod - 1 from ⟨hr, h2, heq⟩)
  by_cases hodd : ∀ a ∈ x, Odd a
  · exact Or.inl hodd
  · apply Or.inr
    apply (spoofLehmer_base_not_modEq_one_prime x k hspoof.1 hspoof.2).2
    simpa [IsOddSpoof, spoofOfBases] using hodd

private def nextIndices (pre : List ℕ) (lo upper : ℕ) : List ℕ :=
  if pre = [] then List.range' lo (upper + 1 - lo)
  else List.range' lo ((upper + 2 - lo) / 2) 2

private theorem mem_nextIndices (pre : List ℕ) (lo upper a : ℕ) (t : List ℕ)
    (hprev : lo ∈ pre ∨ pre = [])
    (hp : (∀ b ∈ pre ++ a :: t, Odd b) ∨ ∀ b ∈ pre ++ a :: t, Even b)
    (ha : a ∈ List.range' lo (upper + 1 - lo)) : a ∈ nextIndices pre lo upper := by
  unfold nextIndices
  split_ifs with hpre
  · exact ha
  · have hlo : lo ∈ pre := hprev.resolve_right hpre
    have hmod : a % 2 = lo % 2 := by
      have ham : a ∈ pre ++ a :: t := List.mem_append_right _ (by simp)
      have hlom : lo ∈ pre ++ a :: t := List.mem_append_left _ hlo
      rcases hp with hp | hp
      · rw [Nat.odd_iff.mp (hp a ham), Nat.odd_iff.mp (hp lo hlom)]
      · rw [Nat.even_iff.mp (hp a ham), Nat.even_iff.mp (hp lo hlom)]
    have hab := List.mem_range'_1.mp ha
    apply List.mem_range'.mpr
    refine ⟨(a - lo) / 2, ?_, ?_⟩ <;> omega

private def certified (pre : List ℕ) (p q lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    if p < q then
      if n = 0 then
        let a := (q - 1) / (q - p)
        if (q - 1) % (q - p) = 0 ∧ lo ≤ a then
          decide (pre ++ [a] ∈ evaluatedSolutions)
        else true
      else
        (nextIndices pre lo ((n + 1) * q / (q - p))).all fun a =>
          certified (pre ++ [a]) (p * a) (q * (a - 1)) a n
    else true

private theorem certified_sound (n : ℕ) (pre : List ℕ) (p q lo : ℕ) (l : List ℕ)
    (hc : certified pre p q lo n = true) (hl : l ∈ search p q lo n)
    (hp : (∀ a ∈ pre ++ l, Odd a) ∨ ∀ a ∈ pre ++ l, Even a)
    (hprev : lo ∈ pre ∨ pre = []) :
    pre ++ l ∈ evaluatedSolutions := by
  induction n generalizing pre p q lo l with
  | zero => simp [search] at hl
  | succ n ih =>
    have hqp := search_gap p q lo (n + 1) l hl
    cases n with
    | zero =>
      simp only [search, ite_eq_left hqp, ite_true] at hl
      split_ifs at hl with htest
      · obtain rfl := List.mem_singleton.mp hl
        simpa only [certified, ite_eq_left hqp, ite_true, ite_eq_left htest,
          decide_eq_true_eq] using hc
      · simp at hl
    | succ n =>
      simp only [search, ite_eq_left hqp, Nat.succ_ne_zero, ite_false,
        List.mem_flatMap, List.mem_map] at hl
      obtain ⟨a, ha, t, ht, rfl⟩ := hl
      simp only [certified, ite_eq_left hqp, Nat.succ_ne_zero, ite_false] at hc
      have hca := List.all_eq_true.mp hc a (mem_nextIndices pre lo
        ((n + 1 + 1) * q / (q - p)) a t hprev hp ha)
      simpa only [List.append_assoc, List.singleton_append] using
        ih (pre ++ [a]) (p * a) (q * (a - 1)) a t hca ht
          (by simpa only [List.append_assoc, List.singleton_append] using hp)
          (Or.inl (List.mem_append_right _ (by simp)))

private theorem certified_roots :
    (List.range' 2 5).all (fun r =>
      (List.range' 2 (2 ^ r - 2)).all (fun k => certified [] 1 k 2 r)) = true := by
  decide +kernel

private theorem actual_mem_evaluated (l : List ℕ) (hl : l ∈ solutionLists) :
    l ∈ evaluatedSolutions := by
  change l ∈ (List.range' 2 5).flatMap (fun r =>
    (List.range' 2 (2 ^ r - 2)).flatMap (fun k => search 1 k 2 r)) at hl
  obtain ⟨r, hr, hrl⟩ := List.mem_flatMap.mp hl
  obtain ⟨k, hk, hl⟩ := List.mem_flatMap.mp hrl
  have hc := List.all_eq_true.mp (List.all_eq_true.mp certified_roots r hr) k hk
  have hscope := (mem_solutionMultisets (l : Multiset ℕ)).mp
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,
      List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨k, hk, hl⟩⟩, rfl⟩))
  have hpar := solution_uniform (l : Multiset ℕ) hscope.1 hscope.2.2
  have hp : (∀ a ∈ [] ++ l, Odd a) ∨ ∀ a ∈ [] ++ l, Even a := by
    simpa only [List.nil_append, Multiset.mem_coe] using hpar
  simpa only [List.nil_append] using
    certified_sound r [] 1 k 2 l hc hl hp (Or.inr rfl)

private theorem evaluated_valid :
    evaluatedSolutions.all (fun l => decide (2 ≤ l.length ∧ l.length ≤ 6 ∧
      (∀ a ∈ l, 2 ≤ a) ∧ ∃ k ∈ List.range' 2 62,
        (k : ℤ) * (l.map (fun a : ℕ => (a : ℤ) - 1)).prod =
          (l.map (fun a : ℕ => (a : ℤ))).prod - 1)) = true := by
  decide +kernel

private def evaluatedMultisets : Finset (Multiset ℕ) :=
  (List.map (fun l : List ℕ => (l : Multiset ℕ)) evaluatedSolutions).toFinset

private theorem solutionMultisets_evaluated : solutionMultisets = evaluatedMultisets := by
  ext x
  constructor
  · intro hx
    simp only [solutionMultisets, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, actual_mem_evaluated l hl, rfl⟩)
  · intro hx
    simp only [evaluatedMultisets, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    have hv := of_decide_eq_true (List.all_eq_true.mp evaluated_valid l hl)
    obtain ⟨hr, hr6, h2, k, hk, heq⟩ := hv
    have hk2 := (List.mem_range'_1.mp hk).1
    apply (mem_solutionMultisets (l : Multiset ℕ)).mpr
    refine ⟨by simpa only [Multiset.coe_card] using hr,
      by simpa only [Multiset.coe_card] using hr6,
      fun a ha => h2 a (Multiset.mem_coe.mp ha), k, ?_, ?_⟩
    · exact_mod_cast (by omega : 0 < k)
    · simpa only [Multiset.map_coe, Multiset.prod_coe] using heq

private theorem computed_counts :
    solutionMultisets.card = 76 ∧
    (solutionMultisets.filter (fun x => ∀ a ∈ x, Odd a)).card = 31 ∧
    (solutionMultisets.filter (fun x => ∀ a ∈ x, Even a)).card = 45 := by
  simp only [solutionMultisets_evaluated, evaluatedMultisets]
  decide +kernel

@[expose] public section

/-- **Solutions of the Lehmer equation with at most six variables.** Call a finite multiset
$\{x_1, \dots, x_r\}$ of natural numbers a solution of the Lehmer equation if $x_i \ge 2$ for
every $i$ and $k (x_1 - 1) \cdots (x_r - 1) = x_1 \cdots x_r - 1$ for some integer $k > 0$.
There are exactly $76$ solutions with $2 \le r \le 6$ (counted over all such $r$ together).
Exactly $31$ of them have every $x_i$ odd, and exactly $45$ have every $x_i$ even.

Solutions are counted as multisets, that is, up to the order of the $x_i$, as in Tables 1 and 2.

Source: Grant Molnar and Guntas Singh, *Spoof Lehmer Factorizations*, INTEGERS 26 (2026),
Article A33, Theorem 2 (`integers-2026-A33-thm-2`). -/
public theorem lehmerEquation_solutions_count :
    Set.ncard {x : Multiset ℕ | 2 ≤ Multiset.card x ∧ Multiset.card x ≤ 6 ∧
      IsLehmerEquationSolution x} = 76 ∧
    Set.ncard {x : Multiset ℕ | 2 ≤ Multiset.card x ∧ Multiset.card x ≤ 6 ∧
      IsLehmerEquationSolution x ∧ ∀ a ∈ x, Odd a} = 31 ∧
    Set.ncard {x : Multiset ℕ | 2 ≤ Multiset.card x ∧ Multiset.card x ≤ 6 ∧
      IsLehmerEquationSolution x ∧ ∀ a ∈ x, Even a} = 45 := by
  have hall : {x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧ IsLehmerEquationSolution x} =
      (solutionMultisets : Set (Multiset ℕ)) := by
    ext x
    exact (mem_solutionMultisets x).symm
  have hodd : {x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧
      IsLehmerEquationSolution x ∧ ∀ a ∈ x, Odd a} =
      (solutionMultisets.filter (fun x => ∀ a ∈ x, Odd a) : Set (Multiset ℕ)) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, mem_solutionMultisets, Set.mem_ofPred_eq,
      and_assoc]
  have heven : {x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧
      IsLehmerEquationSolution x ∧ ∀ a ∈ x, Even a} =
      (solutionMultisets.filter (fun x => ∀ a ∈ x, Even a) : Set (Multiset ℕ)) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, mem_solutionMultisets, Set.mem_ofPred_eq,
      and_assoc]
  rw [hall, hodd, heven, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact computed_counts

end

end MetaMathlibExt
