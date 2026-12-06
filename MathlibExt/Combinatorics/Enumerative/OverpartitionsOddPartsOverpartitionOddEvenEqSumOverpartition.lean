/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Overpartitions of even numbers into odd parts

The even-degree odd-part overpartition counts are a convolution of unrestricted
overpartition counts with the square theta series at `X²`.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 10.
-/

namespace MetaMathlibExt

open PowerSeries

private lemma theta_coeff_window (d : ℕ) (hd : d ≠ 0) (a : ℤ) (n i : ℕ) (hi : i ≤ n) :
    (expand d hd (rescale a squareThetaSeries)).coeff i =
      (if i = 0 then 1 else 0) +
        ∑ k ∈ Finset.Icc 1 n, if d * k ^ 2 = i then 2 * a ^ (k ^ 2) else 0 := by
  classical
  by_cases hzero : i = 0
  · subst i
    rw [Finset.sum_eq_zero]
    · simp [coeff_expand, coeff_rescale, coeff_squareThetaSeries_small.1]
    · intro k hk
      have hkpos := (Finset.mem_Icc.mp hk).1
      have hne : d * k ^ 2 ≠ 0 := mul_ne_zero hd (pow_ne_zero _ (by omega))
      simp [hne]
  rw [ite_eq_right hzero, zero_add]
  by_cases hdiv : d ∣ i
  · obtain ⟨j, rfl⟩ := hdiv
    have hj : j ≠ 0 := by intro h; simp [h] at hzero
    rw [coeff_expand_mul, coeff_rescale, coeff_squareThetaSeries, ite_eq_right hj]
    by_cases hs : j ∈ (Finset.Icc 1 j).image (fun k => k ^ 2)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      have hkle := (Finset.mem_Icc.mp hk).2
      have hkn : k ≤ n := by nlinarith [Nat.one_le_iff_ne_zero.mpr hd]
      rw [ite_eq_left (Finset.mem_image.mpr ⟨k, hk, rfl⟩)]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkn⟩)]
      · simp [mul_comm]
      · intro l hl hne
        have hsq : d * l ^ 2 ≠ d * k ^ 2 := by
          intro h
          exact hne (Nat.pow_left_injective (by decide : 2 ≠ 0)
            (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h))
        simp [hsq]
    · rw [ite_eq_right hs, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hne : d * k ^ 2 ≠ d * j := by
        intro h
        have he := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h
        have hkj : k ≤ j := he ▸ Nat.le_self_pow (by decide) k
        exact hs (Finset.mem_image.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkj⟩, he⟩)
      simp [hne]
  · rw [coeff_expand_of_not_dvd _ _ _ hdiv]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hne : d * k ^ 2 ≠ i := by intro h; exact hdiv ⟨k ^ 2, h.symm⟩
    simp [hne]

private lemma theta_convolution (d : ℕ) (hd : d ≠ 0) (a : ℤ) (F : ℤ⟦X⟧) (n : ℕ) :
    (expand d hd (rescale a squareThetaSeries) * F).coeff n =
      F.coeff n + 2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => d * k ^ 2 ≤ n),
        a ^ (k ^ 2) * F.coeff (n - d * k ^ 2) := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
        ((if i = 0 then 1 else 0) +
          ∑ k ∈ Finset.Icc 1 n, if d * k ^ 2 = i then 2 * a ^ (k ^ 2) else 0) *
            F.coeff (n - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [theta_coeff_window d hd a n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    _ = F.coeff n + ∑ k ∈ Finset.Icc 1 n,
        ∑ i ∈ Finset.range (n + 1),
          if d * k ^ 2 = i then 2 * a ^ (k ^ 2) * F.coeff (n - i) else 0 := by
      simp_rw [add_mul, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkn : d * k ^ 2 ≤ n
      · rw [ite_eq_left hkn, Finset.sum_eq_single_of_mem (d * k ^ 2)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))]
        · simp [mul_assoc]
        · intro i hi hne
          simp [Ne.symm hne]
      · rw [ite_eq_right hkn]
        apply Finset.sum_eq_zero
        intro i hi
        have hne : d * k ^ 2 ≠ i := by
          intro h
          exact hkn (h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        simp [hne]

private lemma square_shift_indices (n : ℕ) :
    (Finset.Icc 1 (2 * n)).filter (fun k => 2 * k ^ 2 ≤ 2 * n) =
      (Finset.Icc 1 n).filter (fun k => k ^ 2 ≤ n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hk := Nat.le_self_pow (by decide : 2 ≠ 0) k
  omega

private lemma even_counts_theta_identity :
    rescale (-1 : ℤ) squareThetaSeries *
        mk (fun n => (overpartitionOddPartsCount (2 * n) : ℤ)) =
      mk (fun n => squareThetaSeries.coeff (2 * n)) := by
  ext n
  have h := theta_convolution 1 one_ne_zero (-1)
    (mk (fun n => (overpartitionOddPartsCount (2 * n) : ℤ))) n
  simp only [expand_one_apply, coeff_mk, one_mul] at h
  rw [h, coeff_mk]
  have hr := overpartitionOdd_square_recurrence (2 * n)
  rw [square_shift_indices, ← coeff_squareThetaSeries] at hr
  refine Eq.trans ?_ hr
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  have hle := (Finset.mem_filter.mp hk).2
  have hsub : 2 * (n - k ^ 2) = 2 * n - 2 * k ^ 2 := by omega
  rw [hsub]
  congr 1
  apply neg_one_pow_congr
  simp [sq, parity_simps]

private lemma theta_even_coeff (n : ℕ) :
    squareThetaSeries.coeff (2 * n) = (expand 2 two_ne_zero squareThetaSeries).coeff n := by
  classical
  have hroot (k : ℕ) (hk : k ^ 2 = 2 * n) : ∃ l, k = 2 * l ∧ n = 2 * l ^ 2 := by
    have he : Even (k ^ 2) := ⟨n, by omega⟩
    obtain ⟨l, hl⟩ := (Nat.even_pow.mp he).1
    refine ⟨l, by omega, ?_⟩
    nlinarith [hl]
  by_cases hd : 2 ∣ n
  · obtain ⟨j, rfl⟩ := hd
    rw [coeff_expand_mul, coeff_squareThetaSeries, coeff_squareThetaSeries]
    by_cases hj : j = 0
    · subst j
      simp
    have hzero : 2 * (2 * j) ≠ 0 := by omega
    rw [ite_eq_right hzero, ite_eq_right hj]
    have hs : 2 * (2 * j) ∈ (Finset.Icc 1 (2 * (2 * j))).image (fun k => k ^ 2) ↔
        j ∈ (Finset.Icc 1 j).image (fun k => k ^ 2) := by
      constructor
      · intro h
        obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
        obtain ⟨l, hkl, hjl⟩ := hroot k he
        have hl : l ^ 2 = j := by omega
        refine Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hl⟩
        · have hkpos := (Finset.mem_Icc.mp hk).1
          omega
        · rw [← hl]
          exact Nat.le_self_pow (by decide) l
      · intro h
        obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
        refine Finset.mem_image.mpr ⟨2 * l, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · have hlpos := (Finset.mem_Icc.mp hl).1
          omega
        · have hlle := (Finset.mem_Icc.mp hl).2
          omega
        · nlinarith [he]
    simp only [hs]
  · rw [coeff_expand_of_not_dvd _ _ _ hd, coeff_squareThetaSeries]
    have hn : 2 * n ≠ 0 := by
      intro h
      have hz : n = 0 := by omega
      exact hd (by rw [hz]; exact dvd_zero 2)
    rw [ite_eq_right hn]
    have hs : 2 * n ∉ (Finset.Icc 1 (2 * n)).image (fun k => k ^ 2) := by
      intro h
      obtain ⟨k, _, he⟩ := Finset.mem_image.mp h
      obtain ⟨l, _, hl⟩ := hroot k he
      exact hd ⟨l ^ 2, hl⟩
    simp [hs]

/-- **Overpartitions of even numbers into odd parts.** Let $\mathrm{po}(m)$ be the number of
overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of overpartitions of $m$.
For every natural number $n$,
$\mathrm{po}(2n) = \overline{p}(n) + 2 \sum_k \overline{p}(n - 2k^2)$, the sum running over
the integers $k \ge 1$ with $2k^2 \le n$.

The sum cannot start at $k = 0$: at $n = 0$ that would give
$\overline{p}(0) + 2 \, \overline{p}(0) = 3$, whereas $\mathrm{po}(0) = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 10 (`integers-2026-A60-thm-10`). -/
public theorem overpartitionOdd_even_eq_sum_overpartition (n : ℕ) :
    overpartitionOddPartsCount (2 * n) =
      Nat.card (Nat.Overpartition n) +
        2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n),
          Nat.card (Nat.Overpartition (n - 2 * k ^ 2)) := by
  let E : ℤ⟦X⟧ := mk fun j => (overpartitionOddPartsCount (2 * j) : ℤ)
  let G : ℤ⟦X⟧ := Nat.Partition.genFun (fun _ _ => (2 : ℤ))
  have htheta : rescale (-1 : ℤ) squareThetaSeries * G = 1 := by
    have h := congrArg (rescale (-1 : ℤ))
      overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
    simpa only [map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one,
      RingHom.id_apply, map_one] using h
  have he : rescale (-1 : ℤ) squareThetaSeries * E =
      expand 2 two_ne_zero squareThetaSeries :=
    even_counts_theta_identity.trans (PowerSeries.ext fun j => by
      simpa only [coeff_mk] using theta_even_coeff j)
  have hE : E = expand 2 two_ne_zero squareThetaSeries * G := by
    calc
      E = 1 * E := (one_mul E).symm
      _ = (rescale (-1 : ℤ) squareThetaSeries * G) * E := by rw [htheta]
      _ = (rescale (-1 : ℤ) squareThetaSeries * E) * G := by ring
      _ = expand 2 two_ne_zero squareThetaSeries * G := by rw [he]
  have hc := congrArg (coeff n) hE
  have hconv := theta_convolution 2 two_ne_zero 1 G n
  simp only [rescale_one, RingHom.id_apply, one_pow, one_mul] at hconv
  rw [hconv] at hc
  simp only [E, coeff_mk, G, ← overpartition_card_eq_coeff_genFun] at hc
  exact_mod_cast hc

end MetaMathlibExt
