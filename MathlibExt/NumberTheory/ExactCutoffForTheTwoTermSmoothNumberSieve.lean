/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib

/-! # The first failure of the two-term sieve for smooth numbers -/

namespace MetaMathlibExt

open Finset Nat

private def large (X y : ℕ) :=
  X.primesLE.filter (y < ·)

private def factors (y n : ℕ) :=
  n.primeFactors.filter (y < ·)

private abbrev k (y n : ℕ) :=
  (factors y n).card

private abbrev A (X y : ℕ) :=
  ∑ p ∈ large X y, X / p

private abbrev B (X y : ℕ) :=
  ∑ t ∈ (large X y).powersetCard 2, X / (t.prod id)

private abbrev psi (X y : ℕ) :=
  (Nat.smoothNumbersUpTo X (y + 1)).card

private def defect (y n : ℕ) :=
  (k y n - 1).choose 2

private theorem subF {X y n : ℕ} (h : n ≤ X) : factors y n ⊆ large X y := by
  intro p hp; rcases mem_filter.mp hp with ⟨d, hy⟩;
  rcases Nat.mem_primeFactors.mp d with ⟨pp, d, hn⟩
  exact
    mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d).trans h, pp⟩, hy⟩

private theorem factor_eq {X y n : ℕ} (hn : 0 < n) (hle : n ≤ X) :
    (large X y).filter (· ∣ n) = factors y n := by
  ext p; simp only [large, factors, mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors];
  constructor
  · rintro ⟨⟨⟨_, hp⟩, hy⟩, hd⟩; exact ⟨⟨hp, hd, hn.ne'⟩, hy⟩
  · rintro ⟨⟨hp, hd, _⟩, hy⟩; exact ⟨⟨⟨(Nat.le_of_dvd hn hd).trans hle, hp⟩, hy⟩, hd⟩

private theorem count_sum {ι : Type*} (X : ℕ) (s : Finset ι) (f : ι → ℕ) :
    (∑ a ∈ s, X / f a) = ∑ i ∈ range X, (s.filter fun a ↦ f a ∣ i + 1).card := by
  simp only [← Nat.card_multiples, Finset.card_filter]; exact Finset.sum_comm

private theorem moments (X y : ℕ) :
    A X y = ∑ i ∈ range X, k y (i + 1) ∧ B X y = ∑ i ∈ range X, (k y (i + 1)).choose 2 := by
  constructor
  · change (∑ t ∈ large X y, X / id t) = _; rw [count_sum X _ id]; apply sum_congr rfl;
    intro i hi;
    exact congrArg Finset.card (factor_eq (y := y) (n := i + 1) (by omega) (mem_range.mp hi))
  · rw [B, count_sum]; apply sum_congr rfl; intro i hi; rw [← card_powersetCard]
    apply congrArg Finset.card; ext t; simp only [mem_filter, mem_powersetCard]; constructor
    · rintro ⟨⟨sub, sz⟩, div⟩; refine ⟨?_, sz⟩; intro p hp; have hs := mem_filter.mp (sub hp)
      exact
        mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr
              ⟨(Nat.mem_primesLE.mp hs.1).2, (Finset.dvd_prod_of_mem id hp).trans div, by
                omega⟩,
            hs.2⟩
    · rintro ⟨sub, sz⟩; refine ⟨⟨sub.trans (subF (mem_range.mp hi)), sz⟩, ?_⟩
      exact
        (Finset.prod_dvd_prod_of_subset _ _ id (sub.trans (filter_subset _ _))).trans
          (Nat.prod_primeFactors_dvd _)

private theorem zero_iff (y n : ℕ) (hn : 0 < n) : k y n = 0 ↔ n ∈ Nat.smoothNumbers (y + 1) := by
  rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem, Nat.mem_smoothNumbers'];
  unfold factors; simp only [mem_filter, Nat.mem_primeFactors]; constructor
  · intro h p hp hd; by_contra! e; exact h p ⟨⟨hp, hd, hn.ne'⟩, by omega⟩
  · rintro h p ⟨⟨hp, hd, _⟩, e⟩; have := h p hp hd; omega

private theorem per (n : ℕ) :
    (1 : ℤ) - n + n.choose 2 - (if n = 0 then 1 else 0) = (n - 1).choose 2 := by
  cases n with
  | zero => decide
  | succ n => rw [show 2 = 1 + 1 by decide, Nat.choose_succ_succ]; simp [Nat.choose_one_right]

private theorem exactDefect (X y : ℕ) :
    (X : ℤ) - A X y + B X y - psi X y = ∑ i ∈ range X, (defect y (i + 1) : ℤ) := by
  have C : psi X y = ∑ i ∈ range X, if k y (i + 1) = 0 then 1 else 0 := by
    unfold psi Nat.smoothNumbersUpTo; rw [Finset.card_filter, Finset.sum_range_succ']
    simp only [show 0 ∉ Nat.smoothNumbers (y + 1) from fun h ↦ h.1 rfl, ite_false, add_zero]
    apply sum_congr rfl; intro i _; by_cases hz : k y (i + 1) = 0
    · simp [hz, (zero_iff _ _ (by omega)).mp hz]
    · simp [hz, (zero_iff _ _ (by omega)).not.mp hz]
  rw [(moments X y).1, (moments X y).2, C]; push_cast
  rw [show (X : ℤ) = ∑ _ ∈ range X, (1 : ℤ) by simp, ← Finset.sum_sub_distrib, ←
    Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro i hi;
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, defect] using per (k y (i + 1))

private theorem cutoff (X y p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (yp : y < p) (pq : p < q) (qr : q < r)
    (gap : ∀ a : ℕ, a.Prime → y < a → a < r → a = p ∨ a = q) :
    (∀ i ∈ range X, k y (i + 1) ≤ 2) ↔ X < p * q * r := by
  constructor
  · intro h; by_contra! ge; let n := p * q * r
    have pos : 0 < n := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
    have inc : { p, q, r } ⊆ factors y n := by
      intro a ha;
      rcases (by simpa using ha : a = p ∨ a = q ∨ a = r) with e | e | e <;> subst a
      · exact
          mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp, ⟨q * r, by dsimp [n]; ring⟩, pos.ne'⟩, yp⟩
      · exact
          mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hq, ⟨p * r, by dsimp [n]; ring⟩, pos.ne'⟩, by omega⟩
      · exact
          mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hr, ⟨p * q, by dsimp [n]; ring⟩, pos.ne'⟩, by omega⟩
    have card := card_le_card inc
    have sz : ({ p, q, r } : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [pq.ne, (pq.trans qr).ne]), card_pair qr.ne]
    rw [sz] at card; have Z := h (n - 1) (mem_range.mpr (by dsimp [n] at *; omega));
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at Z;
    exact (Nat.not_succ_le_self 2) (card.trans Z)
  · intro lt i hi; by_contra! big
    obtain ⟨t, st, ht⟩ := exists_subset_card_eq (by exact big : 3 ≤ (factors y (i + 1)).card)
    let f := t.orderEmbOfFin ht
    have F (j : Fin 3) := mem_filter.mp (st (t.orderEmbOfFin_mem ht j))
    have valid (j : Fin 3) : (f j).Prime ∧ y < f j :=
      ⟨(Nat.mem_primeFactors.mp (F j).1).1, (F j).2⟩
    have a := f.strictMono (by decide : (0 : Fin 3) < 1);
    have b := f.strictMono (by decide : (1 : Fin 3) < 2)
    have lb (j : Fin 3) : p ≤ f j := by
      by_contra! h
      rcases gap _ (valid j).1 (valid j).2 (by omega) with e | e <;> omega
    have q1 : q ≤ f 1 := by
      by_contra! h
      rcases gap _ (valid 1).1 (valid 1).2 (by omega) with e | e <;> have := lb 0 <;> omega
    have r2 : r ≤ f 2 := by
      by_contra! h
      rcases gap _ (valid 2).1 (valid 2).2 h with e | e <;> omega
    have dvd (j : Fin 3) : f j ∣ i + 1 := (Nat.mem_primeFactors.mp (F j).1).2.1
    have cp (u v : Fin 3) (h : u ≠ v) :=
      (Nat.coprime_primes (valid u).1 (valid v).1).mpr (f.injective.ne h)
    have div :=
      (Nat.coprime_mul_iff_left.mpr
            ⟨cp 0 2 (by decide), cp 1 2 (by decide)⟩).mul_dvd_of_dvd_of_dvd
        ((cp 0 1 (by decide)).mul_dvd_of_dvd_of_dvd (dvd 0) (dvd 1)) (dvd 2)
    have le : p * q * r ≤ i + 1 :=
      (Nat.mul_le_mul (Nat.mul_le_mul (lb 0) q1) r2).trans (Nat.le_of_dvd (by omega) div)
    have := mem_range.mp hi; omega

private theorem criterion (X y p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (yp : y < p) (pq : p < q) (qr : q < r)
    (gap : ∀ a, a.Prime → y < a → a < r → a = p ∨ a = q) :
    ((X : ℤ) - A X y + B X y = psi X y) ↔ X < p * q * r := by
  rw [← sub_eq_zero, exactDefect, ← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
  apply Iff.trans _ (cutoff X y p q r hp hq hr yp pq qr gap)
  constructor <;> intro h i hi <;> have H := h i hi
  · unfold defect at H; rw [Nat.choose_eq_zero_iff] at H; omega
  · unfold defect; rw [Nat.choose_eq_zero_iff]; omega

private abbrev Row :=
  ℕ × ℕ × ℕ

private def data (n : ℕ) : Row :=
  (∑ i ∈ range n, k 7 (i + 1), ∑ i ∈ range n, (k 7 (i + 1)).choose 2,
    ∑ i ∈ range n, if k 7 (i + 1) = 0 then 1 else 0)

private def step (n : ℕ) (s : Row) : Row :=
  let l := k 7 n
  (s.1 + l, s.2.1 + l.choose 2, s.2.2 + (if l = 0 then 1 else 0))

private theorem step_data (n : ℕ) : step (n + 1) (data n) = data (n + 1) := by
  simp only [step, data, sum_range_succ]

private def scan : ℕ → ℕ → Row → Row
  | 0, _, s => s
  | k + 1, x, s => scan k (x + 1) (step (x + 1) s)

private theorem scan_data (k x : ℕ) : scan k x (data x) = data (x + k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [scan, step_data, ih]; congr 1; omega

private def verify (x : ℕ) (s : Row) : List (ℕ × Row) → Bool
  | [] => true
  | (y, t) :: rest => decide (x ≤ y) && decide (scan (y - x) x s = t) && verify y t rest

private theorem verify_sound (xs : List (ℕ × Row)) (x : ℕ) (s : Row) (h : data x = s)
    (hv : verify x s xs = true) : ∀ z ∈ xs, data z.1 = z.2 := by
  induction xs generalizing x s with
  | nil => simp
  | cons z zs ih =>
    rcases z with ⟨y, t⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
    have eq : data y = t := by
      have H := scan_data (y - x) x
      rw [show x + (y - x) = y by omega, h] at H
      exact H.symm.trans hv.1.2
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact eq
    · exact ih y t eq hv.2 w hw

private theorem atZero : data 0 = (0, 0, 0) := by decide +kernel

private def samples480 : List (ℕ × Row) :=
  [(48, (19, 0, 29)), (96, (52, 0, 44)), (144, (89, 1, 56)), (192, (129, 2, 65)),
    (240, (172, 4, 72)), (288, (215, 7, 80)), (336, (260, 10, 86)), (384, (305, 13, 92)),
    (432, (353, 18, 97)), (480, (401, 22, 101))]

private theorem at480 : data 480 = (401, 22, 101) := by
  have h : verify 0 (0, 0, 0) samples480 = true := by decide +kernel
  exact verify_sound _ _ _ atZero h (480, _) (by decide +kernel)

private def samples960 : List (ℕ × Row) :=
  [(528, (449, 28, 107)), (576, (498, 33, 111)), (624, (548, 37, 113)), (672, (599, 45, 118)),
    (720, (649, 51, 122)), (768, (699, 58, 127)), (816, (752, 66, 130)),
    (864, (802, 70, 132)), (912, (855, 79, 136)), (960, (908, 86, 138))]

private theorem at960 : data 960 = (908, 86, 138) := by
  have h : verify 480 (401, 22, 101) samples960 = true := by decide +kernel
  exact verify_sound _ _ _ at480 h (960, _) (by decide +kernel)

private def samples1440 : List (ℕ × Row) :=
  [(1008, (961, 95, 142)), (1056, (1013, 102, 145)), (1104, (1066, 108, 146)),
    (1152, (1120, 118, 150)), (1200, (1175, 127, 152)), (1248, (1230, 136, 154)),
    (1296, (1283, 145, 158)), (1344, (1339, 155, 160)), (1392, (1393, 163, 162)),
    (1440, (1448, 172, 164))]

private theorem at1440 : data 1440 = (1448, 172, 164) := by
  have h : verify 960 (908, 86, 138) samples1440 = true := by decide +kernel
  exact verify_sound _ _ _ at960 h (1440, _) (by decide +kernel)

private def samples1920 : List (ℕ × Row) :=
  [(1488, (1503, 181, 166)), (1536, (1558, 191, 169)), (1584, (1614, 201, 171)),
    (1632, (1669, 210, 173)), (1680, (1727, 221, 174)), (1728, (1781, 230, 177)),
    (1776, (1839, 242, 179)), (1824, (1895, 252, 181)), (1872, (1952, 261, 181)),
    (1920, (2008, 272, 184))]

private theorem at1920 : data 1920 = (2008, 272, 184) := by
  have h : verify 1440 (1448, 172, 164) samples1920 = true := by decide +kernel
  exact verify_sound _ _ _ at1440 h (1920, _) (by decide +kernel)

private def samples2000 : List (ℕ × Row) :=
  [(1968, (2066, 284, 186)), (2000, (2103, 290, 187))]

private theorem at2000 : data 2000 = (2103, 290, 187) := by
  have h : verify 1920 (2008, 272, 184) samples2000 = true := by decide +kernel
  exact verify_sound _ _ _ at1920 h (2000, _) (by decide +kernel)

private def samples2400 : List (ℕ × Row) :=
  [(2048, (2161, 303, 190)), (2096, (2219, 314, 191)), (2144, (2275, 323, 192)),
    (2192, (2333, 335, 194)), (2240, (2390, 346, 196)), (2288, (2449, 359, 198)),
    (2336, (2507, 370, 199)), (2384, (2565, 381, 200)), (2400, (2584, 385, 201))]

private theorem at2400 : data 2400 = (2584, 385, 201) := by
  have h : verify 2000 (2103, 290, 187) samples2400 = true := by decide +kernel
  exact verify_sound _ _ _ at2000 h (2400, _) (by decide +kernel)

private def samples2430 : List (ℕ × Row) :=
  [(2430, (2619, 392, 203))]

private theorem at2430 : data 2430 = (2619, 392, 203) := by
  have h : verify 2400 (2584, 385, 201) samples2430 = true := by decide +kernel
  exact verify_sound _ _ _ at2400 h (2430, _) (by decide +kernel)

private def samples2431 : List (ℕ × Row) :=
  [(2431, (2622, 395, 203))]

private theorem at2431 : data 2431 = (2622, 395, 203) := by
  have h : verify 2430 (2619, 392, 203) samples2431 = true := by decide +kernel
  exact verify_sound _ _ _ at2430 h (2431, _) (by decide +kernel)

private theorem actual (n : ℕ) : (A n 7, B n 7, psi n 7) = data n := by
  have Z : psi n 7 = ∑ i ∈ range n, if k 7 (i + 1) = 0 then 1 else 0 := by
    unfold psi Nat.smoothNumbersUpTo; rw [Finset.card_filter, Finset.sum_range_succ']
    simp only [show 0 ∉ Nat.smoothNumbers 8 from fun h ↦ h.1 rfl, ite_false, add_zero]
    apply sum_congr rfl; intro i _; by_cases h : k 7 (i + 1) = 0
    · simp [h, (zero_iff _ _ (by omega)).mp h]
    · simp [h, (zero_iff _ _ (by omega)).not.mp h]
  exact congrArg₂ Prod.mk (moments n 7).1 (congrArg₂ Prod.mk (moments n 7).2 Z)

private theorem value {n : ℕ} {s : Row} (h : data n = s) : psi n 7 = s.2.2 :=
  congrArg (fun z : Row ↦ z.2.2) ((actual n).trans h)

/-- **When the two-term sieve counts smooth integers exactly**

Let $P$ be the primes $p$ with $y<p≤X$, let $A$ be the sum of $⌊X/p⌋$ over $P$,
and let $B$ be the sum of $⌊X/(pq)⌋$ over unordered distinct pairs from $P$.
For $1≤n≤X$ let $k(n)$ count the distinct prime divisors of $n$ larger than $y$.
Then $X-A+B-\Psi(X,y)=\sum_{1≤n≤X}\binom{k(n)-1}{2}$, with summand zero for $k(n)<3$.
The sieve is exact precisely when $X$ is smaller than the product of the first three primes
larger than $y$. At $y=7$ the first overcount is one at $X=11·13·17=2431$;
$\Psi(2430,7)=\Psi(2431,7)=203$ and $\Psi(2000,7)=187$.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=17),
§§3.3–3.4, pp. 283–284, the finite sieve preceding (3.6). The exact remainder and the
threshold follow by counting incidences before using any approximation. -/
public theorem exact_cutoff_for_the_two_term_smooth_number_sieve :
    let P (X y : ℕ) := X.primesLE.filter (y < ·)
    let A (X y : ℕ) := ∑ p ∈ P X y, X / p
    let B (X y : ℕ) := ∑ t ∈ (P X y).powersetCard 2, X / (t.prod id)
    let Ψ (X y : ℕ) := (Nat.smoothNumbersUpTo X (y + 1)).card
    let k (y n : ℕ) := (n.primeFactors.filter (y < ·)).card
    (∀ X y : ℕ,
        (X : ℤ) - A X y + B X y - Ψ X y =
          ∑ i ∈ range X, (((k y (i + 1) - 1).choose 2 : ℕ) : ℤ)) ∧
      (∀ X y p q r : ℕ,
          p.Prime →
            q.Prime →
              r.Prime →
                y < p →
                  p < q →
                    q < r →
                      (∀ a : ℕ, a.Prime → y < a → a < r → a = p ∨ a = q) →
                        ((X : ℤ) - A X y + B X y = Ψ X y ↔ X < p * q * r)) ∧
        (∀ X : ℕ, (X : ℤ) - A X 7 + B X 7 = Ψ X 7 ↔ X < 2431) ∧
          (A 2430 7, B 2430 7, Ψ 2430 7) = (2619, 392, 203) ∧
            (A 2431 7, B 2431 7, Ψ 2431 7) = (2622, 395, 203) ∧ Ψ 2000 7 = 187 := by
  intro P A' B' Ψ k'
  have gap (p : ℕ) (pp : p.Prime) (h : 7 < p) (hr : p < 17) : p = 11 ∨ p = 13 := by
    interval_cases p <;> norm_num at *
  have spec (X : ℕ) :=
    criterion X 7 11 13 17 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) gap
  exact
    ⟨exactDefect, criterion, spec, (actual 2430).trans at2430, (actual 2431).trans at2431,
      value at2000⟩

end MetaMathlibExt
