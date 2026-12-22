/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Classify fourth and sixth product moments of five-prime sets modulo sixty-one -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pr : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def sets : List (List ℕ) :=
  pr.sublistsLen 5

private def choice (i : Fin 462) : List ℕ :=
  sets[i.val]!

private def pairP (s : List ℕ) : List ℕ :=
  s.flatMap (fun a ↦ s.map (fun b ↦ a * b % 61))

private def tripleP (s : List ℕ) : List ℕ :=
  (pairP s).flatMap (fun a ↦ s.map (fun b ↦ a * b % 61))

private def sqmass (l : List ℕ) : ℕ :=
  ∑ r ∈ Finset.range 61, (l.count r) ^ 2

private def splitM (k off : ℕ) (l : List ℕ) : ℕ :=
  match k with
  | 0 => l.length ^ 2
  | r + 1 =>
    let parts := l.partition (fun v ↦ decide (v < off + 2 ^ r));
    splitM r off parts.1 + splitM r (off + 2 ^ r) parts.2

private theorem splitEq (k off : ℕ) (l : List ℕ) (hb : ∀ v ∈ l, off ≤ v ∧ v < off + 2 ^ k) :
    splitM k off l = ∑ r ∈ Finset.range (2 ^ k), (l.count (off + r)) ^ 2 := by
  induction k generalizing off l with
  |
    zero =>
    have hc : l.count off = l.length :=
      List.count_eq_length.mpr
        (by intro v hv; have h := hb v hv; simp only [pow_zero] at h; omega)
    simp [splitM, hc]
  | succ k ih =>
    let p : ℕ → Bool := fun v ↦ decide (v < off + 2 ^ k)
    let a := l.filter p; let b := l.filter (not ∘ p)
    have ha : ∀ v ∈ a, off ≤ v ∧ v < off + 2 ^ k := by
      intro v hv
      obtain ⟨hm, hp⟩ := List.mem_filter.mp hv; exact ⟨(hb v hm).1, of_decide_eq_true hp⟩
    have hh : ∀ v ∈ b, off + 2 ^ k ≤ v ∧ v < off + 2 ^ k + 2 ^ k := by
      intro v hv
      obtain ⟨hm, hp⟩ := List.mem_filter.mp hv; have hi := (hb v hm).2;
      simp only [Nat.two_pow_succ] at hi; change (!decide (v < off + 2 ^ k)) = true at hp;
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hp; omega
    rw [splitM, List.partition_eq_filter_filter];
    change splitM k off a + splitM k (off + 2 ^ k) b = _
    rw [ih _ _ ha, ih _ _ hh, Nat.two_pow_succ, Finset.sum_range_add]; congr 1
    · apply Finset.sum_congr rfl; intro i hi; have z := Finset.mem_range.mp hi;
      change ((l.filter p).count (off + i)) ^ 2 = _;
      rw [List.count_filter (p := p)
          (by change decide (off + i < off + 2 ^ k) = true; exact decide_eq_true (by omega))]
    · apply Finset.sum_congr rfl; intro i _;
      change ((l.filter (not ∘ p)).count (off + 2 ^ k + i)) ^ 2 = _;
      rw [List.count_filter (p := not ∘ p)
          (by
      change (!decide (off + 2 ^ k + i < off + 2 ^ k)) = true; simp)]
      rw [Nat.add_assoc]

private theorem splitId (l : List ℕ) (hl : ∀ v ∈ l, v < 61) : sqmass l = splitM 6 0 l := by
  have z := splitEq 6 0 l (by
  intro v hv; have h := hl v hv; norm_num; omega)
  have h : splitM 6 0 l = ∑ r ∈ Finset.range (61 + 3), (l.count r) ^ 2 := by simpa using z
  rw [Finset.sum_range_add] at h;
  have zero : (∑ i ∈ Finset.range 3, (l.count (61 + i)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero; intro i _;
    rw [List.count_eq_zero_of_not_mem (by intro hm; have t := hl _ hm; omega)]; decide
  rw [zero, Nat.add_zero] at h; exact h.symm

private theorem smallPair (s : List ℕ) : ∀ v ∈ pairP s, v < 61 := by
  intro v hv
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp hv; obtain ⟨b, _, rfl⟩ := List.mem_map.mp h;
  exact Nat.mod_lt _ (by decide)

private theorem smallTriple (s : List ℕ) : ∀ v ∈ tripleP s, v < 61 := by
  intro v hv
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp hv; obtain ⟨b, _, rfl⟩ := List.mem_map.mp h;
  exact Nat.mod_lt _ (by decide)

private def m4 (s : List ℕ) : ℕ :=
  sqmass (pairP s)

private def m6 (s : List ℕ) : ℕ :=
  sqmass (tripleP s)

private def valsG0 : Array ℕ :=
  #[49, 45, 49, 49, 45, 45, 45, 49, 49, 45, 45, 45, 45, 45, 45, 49, 45, 45]

private def valsG1 : Array ℕ :=
  #[45, 45, 45, 45, 57, 49, 53, 45, 45, 53, 45, 53, 49, 53, 45, 45, 53, 45]

private def valsG2 : Array ℕ :=
  #[45, 45, 45, 45, 49, 53, 45, 45, 45, 45, 45, 45, 45, 45, 53, 45, 45, 45]

private def valsG3 : Array ℕ :=
  #[45, 45, 45, 53, 49, 49, 49, 45, 45, 45, 45, 49, 49, 49, 45, 45, 49, 45]

private def valsG4 : Array ℕ :=
  #[45, 45, 45, 49, 49, 49, 45, 45, 49, 45, 53, 53, 45, 45, 53, 53, 53, 65]

private def valsG5 : Array ℕ :=
  #[53, 45, 53, 53, 45, 49, 57, 49, 53, 45, 49, 45, 45, 45, 53, 53, 45, 45]

private def valsG6 : Array ℕ :=
  #[45, 49, 45, 45, 45, 45, 53, 45, 45, 45, 45, 49, 45, 45, 45, 53, 45, 53]

private def valsG7 : Array ℕ :=
  #[53, 49, 49, 45, 53, 45, 45, 45, 53, 57, 53, 45, 53, 45, 45, 49, 53, 49]

private def valsG8 : Array ℕ :=
  #[65, 49, 49, 49, 45, 53, 49, 45, 49, 49, 45, 53, 49, 53, 45, 49, 45, 45]

private def valsG9 : Array ℕ :=
  #[45, 45, 53, 49, 53, 45, 45, 45, 45, 45, 53, 53, 45, 53, 53, 53, 45, 53]

private def valsG10 : Array ℕ :=
  #[45, 45, 49, 49, 45, 53, 49, 45, 45, 49, 45, 53, 53, 65, 53, 53, 45, 45]

private def valsG11 : Array ℕ :=
  #[45, 53, 49, 49, 49, 45, 45, 49, 45, 45, 45, 45, 45, 45, 53, 45, 49, 45]

private def valsG12 : Array ℕ :=
  #[53, 57, 49, 53, 53, 49, 53, 45, 53, 45, 53, 45, 57, 45, 53, 45, 45, 45]

private def valsG13 : Array ℕ :=
  #[53, 45, 45, 45, 45, 49, 45, 45, 45, 53, 45, 45, 53, 45, 49, 45, 45, 53]

private def valsG14 : Array ℕ :=
  #[49, 53, 49, 49, 45, 49, 45, 49, 45, 49, 49, 45, 53, 53, 53, 49, 45, 49]

private def valsG15 : Array ℕ :=
  #[45, 53, 53, 49, 49, 49, 49, 45, 49, 45, 53, 53, 53, 49, 49, 49, 65, 49]

private def valsG16 : Array ℕ :=
  #[45, 49, 45, 65, 65, 53, 53, 53, 45, 45, 49, 45, 45, 53, 45, 53, 53, 45]

private def valsG17 : Array ℕ :=
  #[53, 53, 49, 53, 45, 53, 45, 57, 65, 49, 49, 45, 53, 45, 53, 49, 49, 45]

private def valsG18 : Array ℕ :=
  #[57, 53, 49, 53, 49, 53, 53, 65, 49, 53, 49, 49, 49, 57, 49, 49, 53, 65]

private def valsG19 : Array ℕ :=
  #[45, 49, 45, 45, 45, 53, 49, 49, 53, 57, 49, 49, 57, 57, 61, 45, 49, 45]

private def valsG20 : Array ℕ :=
  #[53, 45, 53, 53, 53, 49, 53, 49, 49, 49, 49, 49, 45, 53, 45, 45, 49, 49]

private def valsG21 : Array ℕ :=
  #[49, 45, 49, 53, 49, 49, 45, 45, 45, 45, 53, 49, 53, 45, 53, 45, 53, 53]

private def valsG22 : Array ℕ :=
  #[45, 53, 45, 53, 49, 45, 53, 49, 49, 49, 53, 49, 45, 53, 49, 53, 49, 45]

private def valsG23 : Array ℕ :=
  #[49, 45, 45, 45, 45, 53, 53, 45, 45, 45, 53, 53, 45, 45, 45, 53, 49, 45]

private def valsG24 : Array ℕ :=
  #[49, 53, 45, 49, 45, 45, 45, 53, 45, 45, 49, 53, 49, 57, 49, 49, 49, 53]

private def valsG25 : Array ℕ :=
  #[45, 49, 45, 49, 49, 45, 45, 45, 45, 45, 49, 45]

private def vals (n : ℕ) : ℕ :=
  let bank : Fin 26 → Array ℕ :=
    ![valsG0, valsG1, valsG2, valsG3, valsG4, valsG5, valsG6, valsG7, valsG8, valsG9, valsG10,
      valsG11, valsG12, valsG13, valsG14, valsG15, valsG16, valsG17, valsG18, valsG19,
      valsG20, valsG21, valsG22, valsG23, valsG24, valsG25];
  (bank (Fin.ofNat 26 (n / 18)))[n % 18]!

private def v6G0 : Array ℕ :=
  #[683, 617, 749, 695, 629, 605, 661, 739, 685, 575, 619, 601, 595, 587, 583, 685, 569, 601]

private def v6G1 : Array ℕ :=
  #[587, 583, 653, 569, 953, 683, 785, 581, 593, 803, 593, 773, 713, 761, 593, 593, 797, 575]

private def v6G2 : Array ℕ :=
  #[685, 571, 587, 595, 757, 815, 685, 587, 607, 599, 601, 635, 589, 569, 775, 593, 605, 583]

private def v6G3 : Array ℕ :=
  #[617, 623, 593, 833, 677, 737, 677, 581, 647, 599, 611, 695, 665, 683, 587, 587, 725, 583]

private def v6G4 : Array ℕ :=
  #[619, 593, 643, 685, 671, 685, 605, 565, 713, 565, 761, 763, 581, 583, 791, 767, 763, 1115]

private def v6G5 : Array ℕ :=
  #[887, 593, 821, 833, 581, 713, 917, 677, 797, 605, 755, 641, 617, 599, 827, 833, 587, 569]

private def v6G6 : Array ℕ :=
  #[569, 719, 599, 619, 599, 589, 761, 589, 581, 569, 601, 683, 581, 605, 589, 821, 575, 767]

private def v6G7 : Array ℕ :=
  #[823, 713, 679, 607, 799, 635, 589, 577, 769, 953, 767, 635, 823, 601, 577, 721, 801, 757]

private def v6G8 : Array ℕ :=
  #[1185, 685, 671, 703, 589, 801, 715, 571, 719, 673, 577, 801, 685, 779, 559, 689, 583, 593]

private def v6G9 : Array ℕ :=
  #[589, 571, 769, 749, 761, 593, 577, 583, 595, 635, 791, 791, 595, 781, 799, 767, 635, 791]

private def v6G10 : Array ℕ :=
  #[577, 589, 707, 679, 607, 813, 691, 593, 589, 689, 601, 803, 775, 1211, 781, 773, 593, 619]

private def v6G11 : Array ℕ :=
  #[595, 793, 677, 677, 701, 583, 583, 685, 593, 617, 605, 583, 583, 571, 761, 575, 725, 571]

private def v6G12 : Array ℕ :=
  #[763, 929, 721, 763, 801, 691, 821, 601, 803, 583, 791, 583, 923, 583, 797, 593, 605, 581]

private def v6G13 : Array ℕ :=
  #[793, 589, 583, 575, 599, 719, 613, 605, 575, 881, 565, 629, 779, 589, 767, 589, 605, 833]

private def v6G14 : Array ℕ :=
  #[689, 881, 677, 707, 575, 701, 557, 701, 611, 719, 671, 599, 773, 773, 803, 787, 583, 689]

private def v6G15 : Array ℕ :=
  #[595, 841, 857, 739, 671, 667, 731, 583, 683, 595, 761, 763, 791, 695, 691, 755, 1157, 773]

private def v6G16 : Array ℕ :=
  #[605, 749, 575, 1145, 1121, 827, 797, 785, 623, 599, 671, 623, 605, 773, 605, 767, 785,
    575]

private def v6G17 : Array ℕ :=
  #[797, 829, 755, 841, 593, 787, 575, 935, 1117, 737, 701, 575, 763, 611, 785, 689, 671, 569]

private def v6G18 : Array ℕ :=
  #[953, 779, 701, 803, 683, 797, 767, 1115, 689, 821, 725, 701, 689, 929, 689, 677, 827,
    1127]

private def v6G19 : Array ℕ :=
  #[577, 707, 589, 599, 571, 809, 731, 697, 857, 971, 725, 679, 923, 953, 1121, 605, 725, 611]

private def v6G20 : Array ℕ :=
  #[797, 593, 821, 797, 767, 689, 797, 671, 677, 689, 677, 677, 581, 811, 581, 581, 689, 677]

private def v6G21 : Array ℕ :=
  #[701, 601, 691, 763, 749, 701, 593, 601, 583, 601, 791, 671, 785, 601, 763, 601, 821, 779]

private def v6G22 : Array ℕ :=
  #[575, 775, 583, 803, 679, 601, 801, 679, 707, 667, 833, 667, 611, 763, 689, 763, 689, 653]

private def v6G23 : Array ℕ :=
  #[689, 623, 601, 607, 589, 797, 797, 587, 577, 605, 785, 797, 595, 629, 599, 787, 683, 607]

private def v6G24 : Array ℕ :=
  #[671, 773, 593, 689, 617, 577, 601, 763, 629, 563, 683, 763, 713, 953, 689, 667, 671, 851]

private def v6G25 : Array ℕ :=
  #[571, 689, 601, 707, 689, 587, 581, 605, 583, 581, 677, 593]

private def v6 (n : ℕ) : ℕ :=
  let bank : Fin 26 → Array ℕ :=
    ![v6G0, v6G1, v6G2, v6G3, v6G4, v6G5, v6G6, v6G7, v6G8, v6G9, v6G10, v6G11, v6G12, v6G13,
      v6G14, v6G15, v6G16, v6G17, v6G18, v6G19, v6G20, v6G21, v6G22, v6G23, v6G24, v6G25];
  (bank (Fin.ofNat 26 (n / 18)))[n % 18]!

private def choices0 : Array (List ℕ) :=
  #[[17, 19, 23, 29, 31], [13, 19, 23, 29, 31], [13, 17, 23, 29, 31], [13, 17, 19, 29, 31],
    [13, 17, 19, 23, 31], [13, 17, 19, 23, 29], [11, 19, 23, 29, 31], [11, 17, 23, 29, 31],
    [11, 17, 19, 29, 31], [11, 17, 19, 23, 31], [11, 17, 19, 23, 29], [11, 13, 23, 29, 31],
    [11, 13, 19, 29, 31], [11, 13, 19, 23, 31], [11, 13, 19, 23, 29], [11, 13, 17, 29, 31]]

private def choices1 : Array (List ℕ) :=
  #[[11, 13, 17, 23, 31], [11, 13, 17, 23, 29], [11, 13, 17, 19, 31], [11, 13, 17, 19, 29],
    [11, 13, 17, 19, 23], [7, 19, 23, 29, 31], [7, 17, 23, 29, 31], [7, 17, 19, 29, 31],
    [7, 17, 19, 23, 31], [7, 17, 19, 23, 29], [7, 13, 23, 29, 31], [7, 13, 19, 29, 31],
    [7, 13, 19, 23, 31], [7, 13, 19, 23, 29], [7, 13, 17, 29, 31], [7, 13, 17, 23, 31]]

private def choices2 : Array (List ℕ) :=
  #[[7, 13, 17, 23, 29], [7, 13, 17, 19, 31], [7, 13, 17, 19, 29], [7, 13, 17, 19, 23],
    [7, 11, 23, 29, 31], [7, 11, 19, 29, 31], [7, 11, 19, 23, 31], [7, 11, 19, 23, 29],
    [7, 11, 17, 29, 31], [7, 11, 17, 23, 31], [7, 11, 17, 23, 29], [7, 11, 17, 19, 31],
    [7, 11, 17, 19, 29], [7, 11, 17, 19, 23], [7, 11, 13, 29, 31], [7, 11, 13, 23, 31]]

private def choices3 : Array (List ℕ) :=
  #[[7, 11, 13, 23, 29], [7, 11, 13, 19, 31], [7, 11, 13, 19, 29], [7, 11, 13, 19, 23],
    [7, 11, 13, 17, 31], [7, 11, 13, 17, 29], [7, 11, 13, 17, 23], [7, 11, 13, 17, 19],
    [5, 19, 23, 29, 31], [5, 17, 23, 29, 31], [5, 17, 19, 29, 31], [5, 17, 19, 23, 31],
    [5, 17, 19, 23, 29], [5, 13, 23, 29, 31], [5, 13, 19, 29, 31], [5, 13, 19, 23, 31]]

private def choices4 : Array (List ℕ) :=
  #[[5, 13, 19, 23, 29], [5, 13, 17, 29, 31], [5, 13, 17, 23, 31], [5, 13, 17, 23, 29],
    [5, 13, 17, 19, 31], [5, 13, 17, 19, 29], [5, 13, 17, 19, 23], [5, 11, 23, 29, 31],
    [5, 11, 19, 29, 31], [5, 11, 19, 23, 31], [5, 11, 19, 23, 29], [5, 11, 17, 29, 31],
    [5, 11, 17, 23, 31], [5, 11, 17, 23, 29], [5, 11, 17, 19, 31], [5, 11, 17, 19, 29]]

private def choices5 : Array (List ℕ) :=
  #[[5, 11, 17, 19, 23], [5, 11, 13, 29, 31], [5, 11, 13, 23, 31], [5, 11, 13, 23, 29],
    [5, 11, 13, 19, 31], [5, 11, 13, 19, 29], [5, 11, 13, 19, 23], [5, 11, 13, 17, 31],
    [5, 11, 13, 17, 29], [5, 11, 13, 17, 23], [5, 11, 13, 17, 19], [5, 7, 23, 29, 31],
    [5, 7, 19, 29, 31], [5, 7, 19, 23, 31], [5, 7, 19, 23, 29], [5, 7, 17, 29, 31]]

private def choices6 : Array (List ℕ) :=
  #[[5, 7, 17, 23, 31], [5, 7, 17, 23, 29], [5, 7, 17, 19, 31], [5, 7, 17, 19, 29],
    [5, 7, 17, 19, 23], [5, 7, 13, 29, 31], [5, 7, 13, 23, 31], [5, 7, 13, 23, 29],
    [5, 7, 13, 19, 31], [5, 7, 13, 19, 29], [5, 7, 13, 19, 23], [5, 7, 13, 17, 31],
    [5, 7, 13, 17, 29], [5, 7, 13, 17, 23], [5, 7, 13, 17, 19], [5, 7, 11, 29, 31]]

private def choices7 : Array (List ℕ) :=
  #[[5, 7, 11, 23, 31], [5, 7, 11, 23, 29], [5, 7, 11, 19, 31], [5, 7, 11, 19, 29],
    [5, 7, 11, 19, 23], [5, 7, 11, 17, 31], [5, 7, 11, 17, 29], [5, 7, 11, 17, 23],
    [5, 7, 11, 17, 19], [5, 7, 11, 13, 31], [5, 7, 11, 13, 29], [5, 7, 11, 13, 23],
    [5, 7, 11, 13, 19], [5, 7, 11, 13, 17], [3, 19, 23, 29, 31], [3, 17, 23, 29, 31]]

private def choices8 : Array (List ℕ) :=
  #[[3, 17, 19, 29, 31], [3, 17, 19, 23, 31], [3, 17, 19, 23, 29], [3, 13, 23, 29, 31],
    [3, 13, 19, 29, 31], [3, 13, 19, 23, 31], [3, 13, 19, 23, 29], [3, 13, 17, 29, 31],
    [3, 13, 17, 23, 31], [3, 13, 17, 23, 29], [3, 13, 17, 19, 31], [3, 13, 17, 19, 29],
    [3, 13, 17, 19, 23], [3, 11, 23, 29, 31], [3, 11, 19, 29, 31], [3, 11, 19, 23, 31]]

private def choices9 : Array (List ℕ) :=
  #[[3, 11, 19, 23, 29], [3, 11, 17, 29, 31], [3, 11, 17, 23, 31], [3, 11, 17, 23, 29],
    [3, 11, 17, 19, 31], [3, 11, 17, 19, 29], [3, 11, 17, 19, 23], [3, 11, 13, 29, 31],
    [3, 11, 13, 23, 31], [3, 11, 13, 23, 29], [3, 11, 13, 19, 31], [3, 11, 13, 19, 29],
    [3, 11, 13, 19, 23], [3, 11, 13, 17, 31], [3, 11, 13, 17, 29], [3, 11, 13, 17, 23]]

private def choices10 : Array (List ℕ) :=
  #[[3, 11, 13, 17, 19], [3, 7, 23, 29, 31], [3, 7, 19, 29, 31], [3, 7, 19, 23, 31],
    [3, 7, 19, 23, 29], [3, 7, 17, 29, 31], [3, 7, 17, 23, 31], [3, 7, 17, 23, 29],
    [3, 7, 17, 19, 31], [3, 7, 17, 19, 29], [3, 7, 17, 19, 23], [3, 7, 13, 29, 31],
    [3, 7, 13, 23, 31], [3, 7, 13, 23, 29], [3, 7, 13, 19, 31], [3, 7, 13, 19, 29]]

private def choices11 : Array (List ℕ) :=
  #[[3, 7, 13, 19, 23], [3, 7, 13, 17, 31], [3, 7, 13, 17, 29], [3, 7, 13, 17, 23],
    [3, 7, 13, 17, 19], [3, 7, 11, 29, 31], [3, 7, 11, 23, 31], [3, 7, 11, 23, 29],
    [3, 7, 11, 19, 31], [3, 7, 11, 19, 29], [3, 7, 11, 19, 23], [3, 7, 11, 17, 31],
    [3, 7, 11, 17, 29], [3, 7, 11, 17, 23], [3, 7, 11, 17, 19], [3, 7, 11, 13, 31]]

private def choices12 : Array (List ℕ) :=
  #[[3, 7, 11, 13, 29], [3, 7, 11, 13, 23], [3, 7, 11, 13, 19], [3, 7, 11, 13, 17],
    [3, 5, 23, 29, 31], [3, 5, 19, 29, 31], [3, 5, 19, 23, 31], [3, 5, 19, 23, 29],
    [3, 5, 17, 29, 31], [3, 5, 17, 23, 31], [3, 5, 17, 23, 29], [3, 5, 17, 19, 31],
    [3, 5, 17, 19, 29], [3, 5, 17, 19, 23], [3, 5, 13, 29, 31], [3, 5, 13, 23, 31]]

private def choices13 : Array (List ℕ) :=
  #[[3, 5, 13, 23, 29], [3, 5, 13, 19, 31], [3, 5, 13, 19, 29], [3, 5, 13, 19, 23],
    [3, 5, 13, 17, 31], [3, 5, 13, 17, 29], [3, 5, 13, 17, 23], [3, 5, 13, 17, 19],
    [3, 5, 11, 29, 31], [3, 5, 11, 23, 31], [3, 5, 11, 23, 29], [3, 5, 11, 19, 31],
    [3, 5, 11, 19, 29], [3, 5, 11, 19, 23], [3, 5, 11, 17, 31], [3, 5, 11, 17, 29]]

private def choices14 : Array (List ℕ) :=
  #[[3, 5, 11, 17, 23], [3, 5, 11, 17, 19], [3, 5, 11, 13, 31], [3, 5, 11, 13, 29],
    [3, 5, 11, 13, 23], [3, 5, 11, 13, 19], [3, 5, 11, 13, 17], [3, 5, 7, 29, 31],
    [3, 5, 7, 23, 31], [3, 5, 7, 23, 29], [3, 5, 7, 19, 31], [3, 5, 7, 19, 29],
    [3, 5, 7, 19, 23], [3, 5, 7, 17, 31], [3, 5, 7, 17, 29], [3, 5, 7, 17, 23]]

private def choices15 : Array (List ℕ) :=
  #[[3, 5, 7, 17, 19], [3, 5, 7, 13, 31], [3, 5, 7, 13, 29], [3, 5, 7, 13, 23],
    [3, 5, 7, 13, 19], [3, 5, 7, 13, 17], [3, 5, 7, 11, 31], [3, 5, 7, 11, 29],
    [3, 5, 7, 11, 23], [3, 5, 7, 11, 19], [3, 5, 7, 11, 17], [3, 5, 7, 11, 13],
    [2, 19, 23, 29, 31], [2, 17, 23, 29, 31], [2, 17, 19, 29, 31], [2, 17, 19, 23, 31]]

private def choices16 : Array (List ℕ) :=
  #[[2, 17, 19, 23, 29], [2, 13, 23, 29, 31], [2, 13, 19, 29, 31], [2, 13, 19, 23, 31],
    [2, 13, 19, 23, 29], [2, 13, 17, 29, 31], [2, 13, 17, 23, 31], [2, 13, 17, 23, 29],
    [2, 13, 17, 19, 31], [2, 13, 17, 19, 29], [2, 13, 17, 19, 23], [2, 11, 23, 29, 31],
    [2, 11, 19, 29, 31], [2, 11, 19, 23, 31], [2, 11, 19, 23, 29], [2, 11, 17, 29, 31]]

private def choices17 : Array (List ℕ) :=
  #[[2, 11, 17, 23, 31], [2, 11, 17, 23, 29], [2, 11, 17, 19, 31], [2, 11, 17, 19, 29],
    [2, 11, 17, 19, 23], [2, 11, 13, 29, 31], [2, 11, 13, 23, 31], [2, 11, 13, 23, 29],
    [2, 11, 13, 19, 31], [2, 11, 13, 19, 29], [2, 11, 13, 19, 23], [2, 11, 13, 17, 31],
    [2, 11, 13, 17, 29], [2, 11, 13, 17, 23], [2, 11, 13, 17, 19], [2, 7, 23, 29, 31]]

private def choices18 : Array (List ℕ) :=
  #[[2, 7, 19, 29, 31], [2, 7, 19, 23, 31], [2, 7, 19, 23, 29], [2, 7, 17, 29, 31],
    [2, 7, 17, 23, 31], [2, 7, 17, 23, 29], [2, 7, 17, 19, 31], [2, 7, 17, 19, 29],
    [2, 7, 17, 19, 23], [2, 7, 13, 29, 31], [2, 7, 13, 23, 31], [2, 7, 13, 23, 29],
    [2, 7, 13, 19, 31], [2, 7, 13, 19, 29], [2, 7, 13, 19, 23], [2, 7, 13, 17, 31]]

private def choices19 : Array (List ℕ) :=
  #[[2, 7, 13, 17, 29], [2, 7, 13, 17, 23], [2, 7, 13, 17, 19], [2, 7, 11, 29, 31],
    [2, 7, 11, 23, 31], [2, 7, 11, 23, 29], [2, 7, 11, 19, 31], [2, 7, 11, 19, 29],
    [2, 7, 11, 19, 23], [2, 7, 11, 17, 31], [2, 7, 11, 17, 29], [2, 7, 11, 17, 23],
    [2, 7, 11, 17, 19], [2, 7, 11, 13, 31], [2, 7, 11, 13, 29], [2, 7, 11, 13, 23]]

private def choices20 : Array (List ℕ) :=
  #[[2, 7, 11, 13, 19], [2, 7, 11, 13, 17], [2, 5, 23, 29, 31], [2, 5, 19, 29, 31],
    [2, 5, 19, 23, 31], [2, 5, 19, 23, 29], [2, 5, 17, 29, 31], [2, 5, 17, 23, 31],
    [2, 5, 17, 23, 29], [2, 5, 17, 19, 31], [2, 5, 17, 19, 29], [2, 5, 17, 19, 23],
    [2, 5, 13, 29, 31], [2, 5, 13, 23, 31], [2, 5, 13, 23, 29], [2, 5, 13, 19, 31]]

private def choices21 : Array (List ℕ) :=
  #[[2, 5, 13, 19, 29], [2, 5, 13, 19, 23], [2, 5, 13, 17, 31], [2, 5, 13, 17, 29],
    [2, 5, 13, 17, 23], [2, 5, 13, 17, 19], [2, 5, 11, 29, 31], [2, 5, 11, 23, 31],
    [2, 5, 11, 23, 29], [2, 5, 11, 19, 31], [2, 5, 11, 19, 29], [2, 5, 11, 19, 23],
    [2, 5, 11, 17, 31], [2, 5, 11, 17, 29], [2, 5, 11, 17, 23], [2, 5, 11, 17, 19]]

private def choices22 : Array (List ℕ) :=
  #[[2, 5, 11, 13, 31], [2, 5, 11, 13, 29], [2, 5, 11, 13, 23], [2, 5, 11, 13, 19],
    [2, 5, 11, 13, 17], [2, 5, 7, 29, 31], [2, 5, 7, 23, 31], [2, 5, 7, 23, 29],
    [2, 5, 7, 19, 31], [2, 5, 7, 19, 29], [2, 5, 7, 19, 23], [2, 5, 7, 17, 31],
    [2, 5, 7, 17, 29], [2, 5, 7, 17, 23], [2, 5, 7, 17, 19], [2, 5, 7, 13, 31]]

private def choices23 : Array (List ℕ) :=
  #[[2, 5, 7, 13, 29], [2, 5, 7, 13, 23], [2, 5, 7, 13, 19], [2, 5, 7, 13, 17],
    [2, 5, 7, 11, 31], [2, 5, 7, 11, 29], [2, 5, 7, 11, 23], [2, 5, 7, 11, 19],
    [2, 5, 7, 11, 17], [2, 5, 7, 11, 13], [2, 3, 23, 29, 31], [2, 3, 19, 29, 31],
    [2, 3, 19, 23, 31], [2, 3, 19, 23, 29], [2, 3, 17, 29, 31], [2, 3, 17, 23, 31]]

private def choices24 : Array (List ℕ) :=
  #[[2, 3, 17, 23, 29], [2, 3, 17, 19, 31], [2, 3, 17, 19, 29], [2, 3, 17, 19, 23],
    [2, 3, 13, 29, 31], [2, 3, 13, 23, 31], [2, 3, 13, 23, 29], [2, 3, 13, 19, 31],
    [2, 3, 13, 19, 29], [2, 3, 13, 19, 23], [2, 3, 13, 17, 31], [2, 3, 13, 17, 29],
    [2, 3, 13, 17, 23], [2, 3, 13, 17, 19], [2, 3, 11, 29, 31], [2, 3, 11, 23, 31]]

private def choices25 : Array (List ℕ) :=
  #[[2, 3, 11, 23, 29], [2, 3, 11, 19, 31], [2, 3, 11, 19, 29], [2, 3, 11, 19, 23],
    [2, 3, 11, 17, 31], [2, 3, 11, 17, 29], [2, 3, 11, 17, 23], [2, 3, 11, 17, 19],
    [2, 3, 11, 13, 31], [2, 3, 11, 13, 29], [2, 3, 11, 13, 23], [2, 3, 11, 13, 19],
    [2, 3, 11, 13, 17], [2, 3, 7, 29, 31], [2, 3, 7, 23, 31], [2, 3, 7, 23, 29]]

private def choices26 : Array (List ℕ) :=
  #[[2, 3, 7, 19, 31], [2, 3, 7, 19, 29], [2, 3, 7, 19, 23], [2, 3, 7, 17, 31],
    [2, 3, 7, 17, 29], [2, 3, 7, 17, 23], [2, 3, 7, 17, 19], [2, 3, 7, 13, 31],
    [2, 3, 7, 13, 29], [2, 3, 7, 13, 23], [2, 3, 7, 13, 19], [2, 3, 7, 13, 17],
    [2, 3, 7, 11, 31], [2, 3, 7, 11, 29], [2, 3, 7, 11, 23], [2, 3, 7, 11, 19]]

private def choices27 : Array (List ℕ) :=
  #[[2, 3, 7, 11, 17], [2, 3, 7, 11, 13], [2, 3, 5, 29, 31], [2, 3, 5, 23, 31],
    [2, 3, 5, 23, 29], [2, 3, 5, 19, 31], [2, 3, 5, 19, 29], [2, 3, 5, 19, 23],
    [2, 3, 5, 17, 31], [2, 3, 5, 17, 29], [2, 3, 5, 17, 23], [2, 3, 5, 17, 19],
    [2, 3, 5, 13, 31], [2, 3, 5, 13, 29], [2, 3, 5, 13, 23], [2, 3, 5, 13, 19]]

private def choices28 : Array (List ℕ) :=
  #[[2, 3, 5, 13, 17], [2, 3, 5, 11, 31], [2, 3, 5, 11, 29], [2, 3, 5, 11, 23],
    [2, 3, 5, 11, 19], [2, 3, 5, 11, 17], [2, 3, 5, 11, 13], [2, 3, 5, 7, 31],
    [2, 3, 5, 7, 29], [2, 3, 5, 7, 23], [2, 3, 5, 7, 19], [2, 3, 5, 7, 17], [2, 3, 5, 7, 13],
    [2, 3, 5, 7, 11]]

private def localSet (n : ℕ) : List ℕ :=
  ((![choices0, choices1, choices2, choices3, choices4, choices5, choices6, choices7,
          choices8, choices9, choices10, choices11, choices12, choices13, choices14,
          choices15, choices16, choices17, choices18, choices19, choices20, choices21,
          choices22, choices23, choices24, choices25, choices26, choices27, choices28] :
        Fin 29 → Array (List ℕ))
      (Fin.ofNat 29 (n / 16)))[n % 16]!

private def checkM (n : ℕ) : Prop :=
  let s := localSet n;
  choice (Fin.ofNat 462 n) = s ∧
    splitM 6 0 (pairP s) = vals n ∧
      splitM 6 0 (tripleP s) = v6 n ∧
        557 ≤ v6 n ∧
          v6 n ≤ 1211 ∧
            (v6 n = 557 ↔ s = [2, 13, 19, 29, 31]) ∧
              (v6 n = 1211 ↔ s = [3, 7, 11, 13, 23]) ∧
                (vals n = 45 →
                  v6 n ≤ 685 ∧
                    (v6 n = 685 ↔ s = [7, 11, 17, 23, 29] ∨ s = [7, 11, 23, 29, 31]))

private theorem calcMC0 : ∀ t : Fin 6, checkM (0 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC1 : ∀ t : Fin 6, checkM (6 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC2 : ∀ t : Fin 6, checkM (12 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC3 : ∀ t : Fin 6, checkM (18 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC4 : ∀ t : Fin 6, checkM (24 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC5 : ∀ t : Fin 6, checkM (30 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC6 : ∀ t : Fin 6, checkM (36 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC7 : ∀ t : Fin 6, checkM (42 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC8 : ∀ t : Fin 6, checkM (48 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC9 : ∀ t : Fin 6, checkM (54 + t.val) := by unfold checkM; decide +kernel

private theorem calcMC10 : ∀ t : Fin 6, checkM (60 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC11 : ∀ t : Fin 6, checkM (66 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC12 : ∀ t : Fin 6, checkM (72 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC13 : ∀ t : Fin 6, checkM (78 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC14 : ∀ t : Fin 6, checkM (84 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC15 : ∀ t : Fin 6, checkM (90 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC16 : ∀ t : Fin 6, checkM (96 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC17 : ∀ t : Fin 6, checkM (102 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC18 : ∀ t : Fin 6, checkM (108 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC19 : ∀ t : Fin 6, checkM (114 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC20 : ∀ t : Fin 6, checkM (120 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC21 : ∀ t : Fin 6, checkM (126 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC22 : ∀ t : Fin 6, checkM (132 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC23 : ∀ t : Fin 6, checkM (138 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC24 : ∀ t : Fin 6, checkM (144 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC25 : ∀ t : Fin 6, checkM (150 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC26 : ∀ t : Fin 6, checkM (156 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC27 : ∀ t : Fin 6, checkM (162 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC28 : ∀ t : Fin 6, checkM (168 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC29 : ∀ t : Fin 6, checkM (174 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC30 : ∀ t : Fin 6, checkM (180 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC31 : ∀ t : Fin 6, checkM (186 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC32 : ∀ t : Fin 6, checkM (192 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC33 : ∀ t : Fin 6, checkM (198 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC34 : ∀ t : Fin 6, checkM (204 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC35 : ∀ t : Fin 6, checkM (210 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC36 : ∀ t : Fin 6, checkM (216 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC37 : ∀ t : Fin 6, checkM (222 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC38 : ∀ t : Fin 6, checkM (228 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC39 : ∀ t : Fin 6, checkM (234 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC40 : ∀ t : Fin 6, checkM (240 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC41 : ∀ t : Fin 6, checkM (246 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC42 : ∀ t : Fin 6, checkM (252 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC43 : ∀ t : Fin 6, checkM (258 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC44 : ∀ t : Fin 6, checkM (264 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC45 : ∀ t : Fin 6, checkM (270 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC46 : ∀ t : Fin 6, checkM (276 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC47 : ∀ t : Fin 6, checkM (282 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC48 : ∀ t : Fin 6, checkM (288 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC49 : ∀ t : Fin 6, checkM (294 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC50 : ∀ t : Fin 6, checkM (300 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC51 : ∀ t : Fin 6, checkM (306 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC52 : ∀ t : Fin 6, checkM (312 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC53 : ∀ t : Fin 6, checkM (318 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC54 : ∀ t : Fin 6, checkM (324 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC55 : ∀ t : Fin 6, checkM (330 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC56 : ∀ t : Fin 6, checkM (336 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC57 : ∀ t : Fin 6, checkM (342 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC58 : ∀ t : Fin 6, checkM (348 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC59 : ∀ t : Fin 6, checkM (354 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC60 : ∀ t : Fin 6, checkM (360 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC61 : ∀ t : Fin 6, checkM (366 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC62 : ∀ t : Fin 6, checkM (372 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC63 : ∀ t : Fin 6, checkM (378 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC64 : ∀ t : Fin 6, checkM (384 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC65 : ∀ t : Fin 6, checkM (390 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC66 : ∀ t : Fin 6, checkM (396 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC67 : ∀ t : Fin 6, checkM (402 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC68 : ∀ t : Fin 6, checkM (408 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC69 : ∀ t : Fin 6, checkM (414 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC70 : ∀ t : Fin 6, checkM (420 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC71 : ∀ t : Fin 6, checkM (426 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC72 : ∀ t : Fin 6, checkM (432 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC73 : ∀ t : Fin 6, checkM (438 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC74 : ∀ t : Fin 6, checkM (444 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC75 : ∀ t : Fin 6, checkM (450 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcMC76 : ∀ t : Fin 6, checkM (456 + t.val) := by
  unfold checkM
  decide +kernel

private theorem calcM (n : ℕ) (hn : n ≤ 461) : checkM n := by
  let b : Fin 77 := ⟨n / 6, by omega⟩; let t : Fin 6 := Fin.ofNat 6 n;
  have h : ∀ b : Fin 77, checkM (6 * b.val + t.val) := by
    intro b; fin_cases b
    · exact calcMC0 t
    · exact calcMC1 t
    · exact calcMC2 t
    · exact calcMC3 t
    · exact calcMC4 t
    · exact calcMC5 t
    · exact calcMC6 t
    · exact calcMC7 t
    · exact calcMC8 t
    · exact calcMC9 t
    · exact calcMC10 t
    · exact calcMC11 t
    · exact calcMC12 t
    · exact calcMC13 t
    · exact calcMC14 t
    · exact calcMC15 t
    · exact calcMC16 t
    · exact calcMC17 t
    · exact calcMC18 t
    · exact calcMC19 t
    · exact calcMC20 t
    · exact calcMC21 t
    · exact calcMC22 t
    · exact calcMC23 t
    · exact calcMC24 t
    · exact calcMC25 t
    · exact calcMC26 t
    · exact calcMC27 t
    · exact calcMC28 t
    · exact calcMC29 t
    · exact calcMC30 t
    · exact calcMC31 t
    · exact calcMC32 t
    · exact calcMC33 t
    · exact calcMC34 t
    · exact calcMC35 t
    · exact calcMC36 t
    · exact calcMC37 t
    · exact calcMC38 t
    · exact calcMC39 t
    · exact calcMC40 t
    · exact calcMC41 t
    · exact calcMC42 t
    · exact calcMC43 t
    · exact calcMC44 t
    · exact calcMC45 t
    · exact calcMC46 t
    · exact calcMC47 t
    · exact calcMC48 t
    · exact calcMC49 t
    · exact calcMC50 t
    · exact calcMC51 t
    · exact calcMC52 t
    · exact calcMC53 t
    · exact calcMC54 t
    · exact calcMC55 t
    · exact calcMC56 t
    · exact calcMC57 t
    · exact calcMC58 t
    · exact calcMC59 t
    · exact calcMC60 t
    · exact calcMC61 t
    · exact calcMC62 t
    · exact calcMC63 t
    · exact calcMC64 t
    · exact calcMC65 t
    · exact calcMC66 t
    · exact calcMC67 t
    · exact calcMC68 t
    · exact calcMC69 t
    · exact calcMC70 t
    · exact calcMC71 t
    · exact calcMC72 t
    · exact calcMC73 t
    · exact calcMC74 t
    · exact calcMC75 t
    · exact calcMC76 t
  have e : 6 * b.val + t.val = n := by change 6 * (n / 6) + n % 6 = n; omega
  exact e ▸ h b

private theorem localM (i : Fin 462) :
    m4 (choice i) = vals i.val ∧
      (let s := choice i;
      557 ≤ m6 s ∧
        m6 s ≤ 1211 ∧
          (m6 s = 557 ↔ s = [2, 13, 19, 29, 31]) ∧
            (m6 s = 1211 ↔ s = [3, 7, 11, 13, 23]) ∧
              (m4 s = 45 →
                m6 s ≤ 685 ∧
                  (m6 s = 685 ↔ s = [7, 11, 17, 23, 29] ∨ s = [7, 11, 23, 29, 31]))) := by
  have h := calcM i.val (by omega); unfold checkM at h; simp only [Fin.ofNat_val_eq_self] at h
  dsimp only; rw [h.1]; unfold m4 m6;
  rw [splitId _ (smallPair _), splitId _ (smallTriple _), h.2.1, h.2.2.1];
  exact ⟨rfl, h.2.2.2⟩

private theorem countM (a : ℕ) :
    (List.finRange 462).countP (fun i ↦ decide (m4 (choice i) = a)) =
      (List.finRange 462).countP (fun i ↦ decide (vals i.val = a)) :=
  by apply List.countP_congr; intro i hi; rw [(localM i).1]

/-- **Classify fourth and sixth product moments of five-prime sets modulo sixty-one**

Choose five primes from $2,3,5,7,11,13,17,19,23,29,31$. For $r=2,3$ let $N_r(a)$ be the
number of length-$r$ sequences of the chosen primes whose product is congruent to $a$ modulo
61, and let $M_{2r}=\sum_{a=0}^{60}N_r(a)^2$.

Among the 462 choices the fourth moments $45,49,53,57,61,65$ occur $204,123,113,12,1,9$ times,
respectively. The unique sixth-moment minimum is $557$ at $\{2,13,19,29,31\}$ and the unique
maximum is $1211$ at $\{3,7,11,13,23\}$. Both $\{7,11,17,23,29\}$ and $\{7,11,23,29,31\}$
have fourth moment $45$, and among the choices with fourth moment $45$ the sixth moment is at
most $685$, with equality exactly at these two sets.

Source: Kannan Soundararajan, [*The distribution of values of zeta and L-functions*](https://arxiv.org/pdf/2112.03389#page=13)
§3, p. 13 after (3.1), on moments of sums over primes and character orthogonality modulo a
prime; compare §2, (2.7) on p. 10, arXiv:2112.03389v1, 6 December 2021. The unweighted
five-prime supports, modulus and exact extrema are derived here. -/
public theorem fourth_and_sixth_product_moments_of_five_prime_sets_modulo_sixty_one :
    let pr : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    let sets : List (List ℕ) := pr.sublistsLen 5
    let choice (i : Fin 462) : List ℕ := sets[i.val]!
    let pairP (s : List ℕ) : List ℕ := s.flatMap (fun a ↦ s.map (fun b ↦ a * b % 61))
    let tripleP (s : List ℕ) : List ℕ :=
      (pairP s).flatMap (fun a ↦ s.map (fun b ↦ a * b % 61))
    let sqmass (l : List ℕ) : ℕ := ∑ r ∈ Finset.range 61, (l.count r) ^ 2
    let m4 (s : List ℕ) : ℕ := sqmass (pairP s)
    let m6 (s : List ℕ) : ℕ := sqmass (tripleP s)
    sets.length = 462 ∧
      (∀ j : Fin 6,
          (List.finRange 462).countP
              (fun i ↦ decide (m4 (choice i) = ![45, 49, 53, 57, 61, 65] j)) =
            ![204, 123, 113, 12, 1, 9] j) ∧
        (∀ s ∈ sets,
            557 ≤ m6 s ∧
              m6 s ≤ 1211 ∧
                (m6 s = 557 ↔ s = [2, 13, 19, 29, 31]) ∧
                  (m6 s = 1211 ↔ s = [3, 7, 11, 13, 23]) ∧
                    (m4 s = 45 →
                      m6 s ≤ 685 ∧
                        (m6 s = 685 ↔ s = [7, 11, 17, 23, 29] ∨ s = [7, 11, 23, 29, 31]))) ∧
          [2, 13, 19, 29, 31] ∈ sets ∧
            [3, 7, 11, 13, 23] ∈ sets ∧
              [7, 11, 17, 23, 29] ∈ sets ∧ [7, 11, 23, 29, 31] ∈ sets ∧
                m4 [7, 11, 17, 23, 29] = 45 ∧ m4 [7, 11, 23, 29, 31] = 45 := by
  intro pr sets choice pairP tripleP sqmass m4 m6
  refine
    ⟨by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by
      decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro j;
    change
      (List.finRange 462).countP
          (fun i ↦ decide (MetaMathlibExt.m4 (MetaMathlibExt.choice i) = _)) =
        _;
    rw [countM]; fin_cases j <;> decide +kernel
  · intro s hs; obtain ⟨n, hn, h⟩ := List.getElem_of_mem hs
    have len : sets.length = 462 := by decide +kernel
    let i : Fin 462 := ⟨n, by omega⟩;
    have eq : MetaMathlibExt.choice i = s := by
      change sets[n]! = s
      exact (getElem!_pos sets n hn).trans h
    exact eq ▸ (localM i).2

end MetaMathlibExt
