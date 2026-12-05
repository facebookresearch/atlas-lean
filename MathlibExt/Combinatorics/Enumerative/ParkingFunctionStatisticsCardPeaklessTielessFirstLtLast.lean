/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
public import MathlibExt.Combinatorics.FineNumber
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SabarFineNumberWhitt
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessParkingFunctionTiesEqSubTwo

/-!
# Peakless-tieless parking functions with first entry below the last

The peakless-tieless parking functions of length `n + 1` whose first entry lies strictly below
the last are counted by the Fine number `F (n + 1)` (`card_peakless_tieless_first_lt_last`).
Comparing the first and last entries partitions the peakless-tieless parking functions into
three endpoint classes; reversal identifies the two strict classes, while deleting the first
entry identifies the equal-endpoint class with the strict class one length below. The count
satisfies the same recurrence as the Fine numbers, which follows for the latter from Whitt's
generalized Catalan numbers.

## References

* Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
  Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
  Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6 (arXiv:2312.16786).
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- `w` has no ties. -/
local notation "NoTies" w:max => ∀ i j, j.val = i.val + 1 → w i ≠ w j

set_option quotPrecheck false in
/-- `w` has no peaks. -/
local notation "NoPeaks" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w i < w j ∧ w k < w j)

set_option quotPrecheck false in
/-- The peakless-tieless parking functions `PTPF_n`. -/
local notation "ptpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoPeaks f)
    Finset.univ

set_option quotPrecheck false in
/-- Number of `α ∈ PTPF_m` whose first and last entries satisfy `r`. -/
local notation "ptpfEnds" m:max r:max =>
  ((ptpfSet m).filter (fun f => ∃ i j : Fin m, i.val = 0 ∧ j.val + 1 = m ∧ r (f i) (f j))).card

-- The witnesses for the endpoint comparison are the first and last positions.
private lemma mem_filter_ends {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop)
    [DecidableRel r] (f : Fin (n + 1) → Fin (n + 1)) :
    f ∈ (ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ r (g i) (g j)) ↔
      f ∈ ptpfSet (n + 1) ∧ r (f 0) (f (Fin.last n)) := by
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hf, i, j, hi, hj, h⟩
    have hi0 : i = 0 := Fin.ext hi
    have hjl : j = Fin.last n := Fin.ext (by simp; omega)
    rw [hi0, hjl] at h
    exact ⟨hf, h⟩
  · rintro ⟨hf, h⟩
    exact ⟨hf, 0, Fin.last n, rfl, rfl, h⟩

private lemma mem_filter_lt {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    f ∈ (ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g i < g j) ↔
      f ∈ ptpfSet (n + 1) ∧ f 0 < f (Fin.last n) :=
  mem_filter_ends (fun a b : Fin (n + 1) => a < b) f

private lemma mem_filter_eq {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    f ∈ (ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g i = g j) ↔
      f ∈ ptpfSet (n + 1) ∧ f 0 = f (Fin.last n) :=
  mem_filter_ends (fun a b : Fin (n + 1) => a = b) f

private lemma mem_filter_gt {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    f ∈ (ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g j < g i) ↔
      f ∈ ptpfSet (n + 1) ∧ f (Fin.last n) < f 0 :=
  mem_filter_ends (fun a b : Fin (n + 1) => b < a) f

-- The three endpoint comparisons partition the peakless-tieless parking functions.
private lemma card_ends_partition (n : ℕ) :
    (ptpfSet (n + 1)).card
      = ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b)
      + ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a = b)
      + ptpfEnds (n + 1) (fun a b : Fin (n + 1) => b < a) := by
  have hU : (ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g i < g j) ∪
        ((ptpfSet (n + 1)).filter
          (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g i = g j) ∪
        (ptpfSet (n + 1)).filter
          (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g j < g i))
      = ptpfSet (n + 1) := by
    ext f
    simp only [Finset.mem_union, mem_filter_lt, mem_filter_eq, mem_filter_gt]
    constructor
    · rintro (⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩)
      · exact hf
      · exact hf
      · exact hf
    · intro hf
      rcases lt_trichotomy (f 0) (f (Fin.last n)) with h | h | h
      · exact Or.inl ⟨hf, h⟩
      · exact Or.inr (Or.inl ⟨hf, h⟩)
      · exact Or.inr (Or.inr ⟨hf, h⟩)
  have hd1 : Disjoint
      ((ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g i < g j))
      ((ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g i = g j) ∪
        (ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g j < g i)) := by
    rw [Finset.disjoint_left]
    intro f hlt heqgt
    rw [mem_filter_lt] at hlt
    simp only [Finset.mem_union, mem_filter_eq, mem_filter_gt] at heqgt
    rcases heqgt with ⟨-, heq⟩ | ⟨-, hgt⟩
    · exact (ne_of_lt hlt.2) heq
    · exact (not_lt_of_gt hlt.2) hgt
  have hd2 : Disjoint
      ((ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g i = g j))
      ((ptpfSet (n + 1)).filter
        (fun g => ∃ i j : Fin (n + 1), i.val = 0 ∧ j.val + 1 = n + 1 ∧ g j < g i)) := by
    rw [Finset.disjoint_left]
    intro f heq hgt
    rw [mem_filter_eq] at heq
    rw [mem_filter_gt] at hgt
    exact (ne_of_lt hgt.2) heq.2.symm
  conv_lhs => rw [← hU]
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]

-- At length one the first and last entries coincide, so the strict class is empty.
private lemma ends_one : ptpfEnds 1 (fun a b : Fin 1 => a < b) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ h
  obtain ⟨i, j, hi, hj, hlt⟩ := h
  have hij : i = j := Fin.ext (by omega)
  subst hij
  exact lt_irrefl _ hlt

private lemma fineNumber_one : fineNumber 1 = 0 := by
  norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]

-- The endpoint count satisfies twice the strict class plus the previous one equals Catalan.
private lemma count_recurrence (n : ℕ) (hn : 1 ≤ n) :
    2 * ((ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b) : ℕ) : ℚ)
      + ((ptpfEnds n (fun a b : Fin n => a < b) : ℕ) : ℚ)
      = (catalan (n + 1) : ℚ) := by
  have hpart := card_ends_partition n
  have hcard := card_peakless_tieless_parkingFunction (n + 1) (by omega)
  obtain ⟨hE, hG⟩ := peakless_tieless_ends_card n
  have hnat : 2 * ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b)
      + ptpfEnds n (fun a b : Fin n => a < b) = catalan (n + 1) := by
    rw [hcard, hE hn, hG] at hpart
    omega
  exact_mod_cast hnat

-- The Fine numbers satisfy the same recurrence, via Whitt's generalized Catalan numbers.
private lemma fine_two_add (n : ℕ) (hn : 1 ≤ n) :
    2 * fineNumber (n + 1) + fineNumber n = catalan (n + 1) := by
  have hcurr := two_pow_mul_fineNumber_eq_whittGeneralizedCatalan (n + 1) (by omega)
  have hprev := two_pow_mul_fineNumber_eq_whittGeneralizedCatalan n hn
  have hadd := whittGeneralizedCatalan_two_add_succ (n + 1) (by omega)
  have hsign : (-1 : ℚ) ^ (n + 1) + (-1 : ℚ) ^ n = 0 := by
    rw [pow_succ]
    ring
  rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ] at hcurr
  rw [show n + 1 + 1 = n + 2 by omega] at hcurr hadd
  apply mul_left_cancel₀ (pow_ne_zero (n + 2) (show (2 : ℚ) ≠ 0 by norm_num))
  linear_combination hcurr + hprev + hadd + 3 * hsign

/-- **Peakless-tieless parking functions with first entry below the last.** For every
$n \in \mathbb{N}$, the number of parking functions $(a_1, \dots, a_{n+1})$ of length $n + 1$
with no ties (no $i$ with $a_i = a_{i+1}$), no peaks (no $i$ with $a_{i-1} < a_i$ and
$a_i > a_{i+1}$) and $a_1 < a_{n+1}$ is the Fine number $F(n + 1)$, indexed from $0$ so that
$F(0) = 1$.

In the indexing of OEIS A000957, $F(n + 1)$ is the term of index $n + 2$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 41
(`jis-2024-24.8.6-thm-41`). -/
public theorem card_peakless_tieless_first_lt_last (n : ℕ) :
    ((ptpfEnds (n + 1) (fun a b : Fin (n + 1) => a < b) : ℕ) : ℚ) = fineNumber (n + 1) := by
  induction n with
  | zero =>
    rw [(rfl : (0 : ℕ) + 1 = 1), ends_one, fineNumber_one, Nat.cast_zero]
  | succ k ih =>
    have hcount := count_recurrence (k + 1) (by omega)
    have hfine := fine_two_add (k + 1) (by omega)
    linear_combination (1 / 2 : ℚ) * hcount - (1 / 2) * hfine - (1 / 2) * ih

end MetaMathlibExt
