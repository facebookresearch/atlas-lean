/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import all MathlibExt.NumberTheory.ArithmeticFunction.FourTriangularNumbers
import all MathlibExt.NumberTheory.GlaisherPartitionSigmaConvolutionModFive
import MathlibExt.NumberTheory.SumSquares.JacobiFourSquares
import MathlibExt.NumberTheory.SquareRepresentationCongruences
import MathlibExt.NumberTheory.TriangularRepresentationWindow
import MathlibExt.RingTheory.PowerSeries.PowerRecursion
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination

/-!
# Power recursions for Glaisher's divisor functions

The fourth powers come from the formulas for sums of four squares and four triangular numbers.
For `D = oddSeries 1` and `B = oddSeries 3`, the series of divisor sums with odd
cofactor, the key identity is `4D² = B - X D'`. In the convolution, write
`4ab = (a + b)² - (a - b)²` and use the two rearrangements from the proof of
the four-triangular-number formula. Only the diagonal terms survive. The odd part
of `D` then gives the eighth power of the triangular theta series. Combining the
same identity with Ramanujan's divisor convolution gives the eighth power of the
square theta series. Finally apply the power recursion with exponent pairs
`(4, 1)`, `(8, 1)` and `(8, 4)` to each theta series.
-/

open PowerSeries Finset
open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt
namespace GlaisherPower

open FourTriangular

noncomputable section

private def pairs (n : ℕ) := n.divisorsAntidiagonal.filter fun p => Odd p.2

private lemma mem_pairs {n a x : ℕ} :
    (a, x) ∈ pairs n ↔ 0 < a ∧ 0 < x ∧ a * x = n ∧ Odd x := by
  simp only [pairs, mem_filter, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨⟨rfl, h⟩, ho⟩
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul h),
      Nat.pos_of_ne_zero (right_ne_zero_of_mul h), rfl, ho⟩
  · rintro ⟨ha, hx, rfl, ho⟩
    exact ⟨⟨rfl, (Nat.mul_pos ha hx).ne'⟩, ho⟩

private def oddSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ p ∈ pairs n, (p.1 : ℤ) ^ k

private lemma coeff_odd_sq (n : ℕ) :
    coeff n (oddSeries 1 ^ 2) = ∑ q ∈ ftnOddQuad n, (q.1 : ℤ) * q.2.2.1 := by
  rw [sq, coeff_mul]
  simp only [oddSeries, coeff_mk, pow_one, sum_mul]
  simp only [mul_sum]
  simp_rw [← sum_product']
  rw [sum_sigma']
  apply sum_nbij' (fun p => (p.2.1.1, p.2.1.2, p.2.2))
    (fun q => ⟨(q.1 * q.2.1, q.2.2.1 * q.2.2.2), ((q.1, q.2.1), q.2.2)⟩)
  · rintro ⟨⟨i, j⟩, ⟨a, x⟩, ⟨b, y⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal, mem_product, mem_pairs] at h
    obtain ⟨h, ⟨ha, hx, rfl, hxo⟩, hb, hy, rfl, hyo⟩ := h
    exact (ftn_mem_oddQuad ..).mpr ⟨ha, hx, hb, hy, h, hxo, hyo⟩
  · rintro ⟨a, x, b, y⟩ h
    obtain ⟨ha, hx, hb, hy, he, hxo, hyo⟩ := (ftn_mem_oddQuad ..).mp h
    exact mem_sigma.mpr ⟨mem_antidiagonal.mpr he, mem_product.mpr
      ⟨mem_pairs.mpr ⟨ha, hx, rfl, hxo⟩, mem_pairs.mpr ⟨hb, hy, rfl, hyo⟩⟩⟩
  · rintro ⟨⟨i, j⟩, ⟨a, x⟩, ⟨b, y⟩⟩ h
    simp only [mem_sigma, mem_product, mem_pairs] at h
    obtain ⟨_, ⟨_, _, rfl, _⟩, _, _, rfl, _⟩ := h
    rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

-- For equal cofactors split the divisor d into two positive parts in d - 1 ways.
private lemma equal_cofactors (n : ℕ) :
    ∑ q ∈ ftnOddQuad n with q.2.1 = q.2.2.2, ((q.1 + q.2.2.1 : ℕ) : ℤ) ^ 2 =
      ∑ p ∈ pairs n, ((p.1 : ℤ) - 1) * (p.1 : ℤ) ^ 2 := by
  trans ∑ t ∈ (pairs n).sigma (fun p => Ico 1 p.1), (t.1.1 : ℤ) ^ 2
  · apply sum_nbij' (fun q => ⟨(q.1 + q.2.2.1, q.2.1), q.1⟩)
      (fun t => (t.2, t.1.2, t.1.1 - t.2, t.1.2))
    · rintro ⟨a, x, b, y⟩ h
      simp only [mem_filter, ftn_mem_oddQuad] at h
      obtain ⟨⟨ha, hx, hb, _, he, ho, _⟩, rfl⟩ := h
      dsimp only
      exact mem_sigma.mpr ⟨mem_pairs.mpr ⟨by omega, hx, by rwa [add_mul], ho⟩,
        mem_Ico.mpr ⟨ha, show a < a + b by omega⟩⟩
    · rintro ⟨⟨d, x⟩, a⟩ h
      simp only [mem_sigma, mem_pairs, mem_Ico] at h
      obtain ⟨⟨_, hx, he, ho⟩, ha, hd⟩ := h
      dsimp only
      exact mem_filter.mpr ⟨(ftn_mem_oddQuad ..).mpr ⟨ha, hx, by omega, hx,
        by rw [← add_mul, Nat.add_sub_of_le hd.le, he], ho, ho⟩, rfl⟩
    · rintro ⟨a, x, b, y⟩ h
      simp only [mem_filter] at h
      simp [h.2]
    · rintro ⟨⟨d, x⟩, a⟩ h
      have ha : a < d := (mem_Ico.mp (mem_sigma.mp h).2).2
      simp [Nat.add_sub_of_le ha.le]
    · exact fun _ _ => rfl
  · rw [sum_sigma]
    refine sum_congr rfl ?_
    rintro ⟨d, x⟩ h
    have hd := (mem_pairs.mp h).1
    simp [Nat.card_Ico, Nat.cast_sub hd]

-- With equal divisors there are (x - 1) / 2 odd-even splittings of the cofactor x.
private lemma equal_divisors (n : ℕ) :
    2 * ∑ q ∈ ftnLiouvilleTriples n with q.2.2.1 = q.1, (q.1 : ℤ) ^ 2 =
      ∑ p ∈ pairs n, ((p.2 : ℤ) - 1) * (p.1 : ℤ) ^ 2 := by
  have h : (∑ q ∈ ftnLiouvilleTriples n with q.2.2.1 = q.1, (q.1 : ℤ) ^ 2) =
      ∑ t ∈ (pairs n).sigma (fun p => range (p.2 / 2)), (t.1.1 : ℤ) ^ 2 := by
    apply sum_nbij' (fun q => ⟨(q.1, q.2.1 + q.2.2.2), q.2.1 / 2⟩)
      (fun t => (t.1.1, 2 * t.2 + 1, t.1.1, t.1.2 - (2 * t.2 + 1)))
    · rintro ⟨a, x, b, y⟩ h
      simp only [mem_filter, ftn_mem_liouvilleTriples, Nat.odd_iff, Nat.even_iff] at h
      obtain ⟨⟨ha, hx, _, hy, he, hxo, hye⟩, rfl⟩ := h
      dsimp only
      exact mem_sigma.mpr ⟨mem_pairs.mpr ⟨ha, by omega, by rwa [mul_add],
        Nat.odd_iff.mpr (by omega)⟩, mem_range.mpr (show x / 2 < (x + y) / 2 by omega)⟩
    · rintro ⟨⟨d, x⟩, a⟩ h
      simp only [mem_sigma, mem_pairs, mem_range, Nat.odd_iff] at h
      obtain ⟨⟨hd, _, he, ho⟩, ha⟩ := h
      dsimp only
      exact mem_filter.mpr ⟨(ftn_mem_liouvilleTriples ..).mpr ⟨hd, by omega, hd, by omega,
        by rw [← mul_add, Nat.add_sub_of_le (by omega), he], ⟨a, rfl⟩,
        Nat.even_iff.mpr (by omega)⟩, rfl⟩
    · rintro ⟨a, x, b, y⟩ h
      simp only [mem_filter, ftn_mem_liouvilleTriples, Nat.odd_iff] at h
      have hx := h.1.2.2.2.2.2.1
      simp [h.2, show 2 * (x / 2) + 1 = x by omega]
    · rintro ⟨⟨d, x⟩, a⟩ h
      have ha : a < x / 2 := mem_range.mp (mem_sigma.mp h).2
      simp [Nat.add_sub_of_le (by omega : 2 * a + 1 ≤ x), show (2*a + 1) / 2 = a by omega]
    · exact fun _ _ => rfl
  rw [h, sum_sigma, mul_sum]
  refine sum_congr rfl ?_
  rintro ⟨d, x⟩ hp
  have ho := Nat.odd_iff.mp (mem_pairs.mp hp).2.2.2
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  congr 1
  omega

private lemma odd_sq (n : ℕ) :
    4 * coeff n (oddSeries 1 ^ 2) = coeff n (oddSeries 3) - n * coeff n (oddSeries 1) := by
  have hadd := ftn_oddQuad_sum_add_decomp n (fun z => z ^ 2)
  have hsub := ftn_oddQuad_sum_sub_decomp n (fun z => z ^ 2) (by intro z; ring)
  have hshift := ftn_liouvilleTriples_shift n (fun z => z ^ 2)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at hsub
  rw [coeff_odd_sq, mul_sum]
  calc
    _ = (∑ q ∈ ftnOddQuad n, ((q.1 + q.2.2.1 : ℕ) : ℤ) ^ 2) -
        ∑ q ∈ ftnOddQuad n, ((q.1 : ℤ) - q.2.2.1) ^ 2 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by push_cast; ring
    _ = (∑ p ∈ pairs n, ((p.1 : ℤ) - 1) * (p.1 : ℤ) ^ 2) -
        ∑ p ∈ pairs n, ((p.2 : ℤ) - 1) * (p.1 : ℤ) ^ 2 := by
      rw [hadd, hsub, hshift, ← equal_cofactors, ← equal_divisors]; ring
    _ = _ := by
      simp only [oddSeries, coeff_mk, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl ?_
      rintro ⟨d, x⟩ hp
      rw [← (mem_pairs.mp hp).2.2.1]; push_cast; ring

private def sig (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (σ k n : ℤ)

local notation "dbl" => (expand 2 (by decide) : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ)
local notation "alt" => (rescale (-1 : ℤ))

private lemma coeff_sig (k n : ℕ) : coeff n (sig k) = (σ k n : ℤ) := coeff_mk _ _

private lemma odd_eq (k : ℕ) : oddSeries k = sig k - dbl (sig k) := by
  ext n
  have hs (m : ℕ) : coeff m (sig k) = ∑ p ∈ m.divisorsAntidiagonal, (p.1 : ℤ) ^ k := by
    rw [coeff_sig, ArithmeticFunction.sigma_apply, Nat.cast_sum,
      Nat.sum_divisorsAntidiagonal (fun d _ => (d : ℤ) ^ k)]
    simp
  rw [map_sub, hs, eq_sub_iff_add_eq, oddSeries, coeff_mk]
  refine Eq.trans (congrArg (_ + ·) ?_) (sum_filter_add_sum_filter_not
    n.divisorsAntidiagonal (fun p => Odd p.2) (fun p => (p.1 : ℤ) ^ k))
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ho
  · rw [← two_mul, coeff_expand_mul, hs]
    apply sum_nbij' (fun p => (p.1, 2 * p.2)) (fun p => (p.1, p.2 / 2))
    · rintro ⟨a, x⟩ h
      simp only [Nat.mem_divisorsAntidiagonal] at h
      simp only [mem_filter, Nat.mem_divisorsAntidiagonal, Nat.odd_iff]
      rw [mul_left_comm, h.1]; simp [h.2]
    · rintro ⟨a, x⟩ h
      simp only [mem_filter, Nat.mem_divisorsAntidiagonal, Nat.odd_iff] at h
      rw [Nat.mem_divisorsAntidiagonal]
      refine ⟨?_, by omega⟩
      change a * (x / 2) = m
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [mul_left_comm, show 2 * (x / 2) = x by omega, h.1.1]
    · rintro ⟨a, x⟩ _; simp
    · rintro ⟨a, x⟩ h
      simp only [mem_filter, Nat.odd_iff] at h
      simp [show 2 * (x / 2) = x by omega]
    · exact fun _ _ => rfl
  · rw [coeff_expand_of_not_dvd _ _ _ (by rw [Nat.odd_iff] at ho; omega)]
    symm
    apply sum_eq_zero
    rintro ⟨a, x⟩ h
    obtain ⟨h, hn⟩ := mem_filter.mp h
    rw [← (Nat.mem_divisorsAntidiagonal.mp h).1] at ho
    exact (hn (Nat.Odd.of_mul_right ho)).elim

private lemma odd_double (k n : ℕ) :
    coeff (2 * n) (oddSeries k) = 2 ^ k * coeff n (oddSeries k) := by
  simp only [oddSeries, coeff_mk, mul_sum]
  symm
  apply sum_nbij' (fun p => (2 * p.1, p.2)) (fun p => (p.1 / 2, p.2))
  · rintro ⟨d, x⟩ h
    obtain ⟨hd, hx, rfl, ho⟩ := mem_pairs.mp h
    exact mem_pairs.mpr ⟨by positivity, hx, mul_assoc .., ho⟩
  · rintro ⟨d, x⟩ h
    obtain ⟨hd, hx, he, ho⟩ := mem_pairs.mp h
    have heven : 2 ∣ d := (Nat.prime_two.dvd_mul.mp (show 2 ∣ d*x by rw [he]; simp)).resolve_right
      (by rw [Nat.odd_iff] at ho; omega)
    exact mem_pairs.mpr ⟨show 0 < d / 2 by omega, hx,
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
        rw [← mul_assoc, Nat.mul_div_cancel' heven, he]), ho⟩
  · rintro ⟨d, x⟩ _; simp
  · rintro ⟨d, x⟩ h
    obtain ⟨_, _, he, ho⟩ := mem_pairs.mp h
    have heven : 2 ∣ d := (Nat.prime_two.dvd_mul.mp (show 2 ∣ d*x by rw [he]; simp)).resolve_right
      (by rw [Nat.odd_iff] at ho; omega)
    simp [Nat.mul_div_cancel' heven]
  · intro p _; simp [mul_pow]

private def weight (F : PowerSeries ℤ) := PowerSeries.mk fun n => (n : ℤ) * coeff n F

private lemma odd_identity : 4 * oddSeries 1 ^ 2 = oddSeries 3 - weight (oddSeries 1) := by
  ext n
  rw [coeff_ofNat_mul, map_sub, weight, coeff_mk, odd_sq]

private lemma sigma_identity : 12 * sig 1 ^ 2 + 6 * weight (sig 1) = 5 * sig 3 + sig 1 := by
  ext n
  simp only [map_add, coeff_ofNat_mul, weight, coeff_mk]
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_sig, ← mul_assoc]
  by_cases hn : n = 0
  · simp [hn]
  · exact_mod_cast sigma_convolution_identity n hn

-- The odd part of the series with odd cofactors is the ordinary divisor sum at odd indices.
private def odds := oddSeries 1 - 2 * dbl (oddSeries 1)

private lemma odds_even (n : ℕ) : coeff (2 * n) odds = 0 := by
  rw [odds, map_sub, coeff_ofNat_mul, coeff_expand_mul, odd_double]; ring

private lemma odds_odd (n : ℕ) : coeff (2 * n + 1) odds = (σ 1 (2 * n + 1) : ℤ) := by
  have ho : ¬ 2 ∣ 2 * n + 1 := by omega
  rw [odds, map_sub, coeff_ofNat_mul, coeff_expand_of_not_dvd _ _ _ ho, odd_eq, map_sub,
    coeff_expand_of_not_dvd _ _ _ ho, coeff_sig]; ring

private lemma odds_sq : odds ^ 2 = dbl (oddSeries 3) := by
  have h : alt odds = -odds := by
    ext n
    rw [coeff_rescale, map_neg]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ho
    · rw [← two_mul, odds_even]; ring
    · rw [ho.neg_one_pow]; ring
  ext n
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ho
  · rw [← two_mul, coeff_expand_mul]
    have he : coeff (2 * m) (odds * dbl (oddSeries 1)) = 0 := by
      rw [coeff_mul]
      refine sum_eq_zero ?_
      rintro ⟨i, j⟩ hij
      have he : i + j = 2 * m := mem_antidiagonal.mp hij
      by_cases hj : 2 ∣ j
      · obtain ⟨a, ha⟩ : 2 ∣ i := by omega
        dsimp only; rw [ha, odds_even, zero_mul]
      · dsimp only; rw [coeff_expand_of_not_dvd _ _ _ hj, mul_zero]
    have hp : oddSeries 1 ^ 2 = odds ^ 2 + 4 * (odds * dbl (oddSeries 1)) +
        4 * dbl (oddSeries 1 ^ 2) := by rw [odds, map_pow]; ring
    have ht := odd_sq (2 * m)
    rw [hp, map_add, map_add, coeff_ofNat_mul, he, coeff_ofNat_mul, coeff_expand_mul,
      odd_double, odd_double] at ht
    push_cast at ht
    linarith only [ht, odd_sq m]
  · have ht := congrArg (coeff n) (show alt (odds ^ 2) = odds ^ 2 by rw [map_pow, h, neg_sq])
    rw [coeff_rescale, ho.neg_one_pow] at ht
    rw [coeff_expand_of_not_dvd _ _ _ (by rw [Nat.odd_iff] at ho; omega)]
    omega

private def squareDiv := sig 1 - 4 * dbl (dbl (sig 1))

private lemma squareDiv_sq : squareDiv + 4 * squareDiv ^ 2 =
    sig 3 - 2 * dbl (sig 3) + 16 * dbl (dbl (sig 3)) := by
  have w (F : PowerSeries ℤ) : weight (dbl F) = 2 * dbl (weight F) := by
    ext n
    simp only [weight, coeff_mk, coeff_ofNat_mul, coeff_expand]
    split_ifs with h
    · rw [← mul_assoc, ← Nat.cast_ofNat (n := 2) (R := ℤ), ← Nat.cast_mul,
        Nat.mul_div_cancel' h]
    · ring
  have hs : weight (oddSeries 1) = weight (sig 1) - 2 * dbl (weight (sig 1)) := by
    rw [← w, odd_eq]
    ext n; simp [weight, mul_sub]
  have h := odd_identity
  have ho := odds_sq
  rw [hs, odd_eq, odd_eq] at h
  rw [odds, odd_eq, odd_eq] at ho
  have h₂ := congrArg dbl h
  have h₄ := congrArg dbl (congrArg dbl sigma_identity)
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h₂ h₄ ho
  rw [squareDiv]
  linear_combination 6 * h + 12 * h₂ - 8 * ho - sigma_identity + 4 * h₄

private lemma multiples (n k a : ℕ) (ha : 0 < a) :
    ∑ d ∈ n.divisors with a ∣ d, (d : ℤ) ^ k =
      (a : ℤ) ^ k * coeff n (expand a ha.ne' (sig k)) := by
  by_cases hn : a ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [coeff_expand_mul, coeff_sig, ArithmeticFunction.sigma_apply, Nat.cast_sum, mul_sum]
    symm
    apply sum_nbij' (a * ·) (· / a)
    · intro d hd
      obtain ⟨hd, hm⟩ := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ hd,
        mul_ne_zero ha.ne' hm⟩, dvd_mul_right ..⟩
    · intro d hd
      obtain ⟨hd, ⟨j, rfl⟩⟩ := mem_filter.mp hd
      rw [Nat.mul_div_cancel_left _ ha, Nat.mem_divisors]
      rw [Nat.mem_divisors] at hd
      exact ⟨Nat.dvd_of_mul_dvd_mul_left ha hd.1, right_ne_zero_of_mul hd.2⟩
    · exact fun _ _ => Nat.mul_div_cancel_left _ ha
    · exact fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2
    · intro d _; simp [mul_pow]
  · rw [coeff_expand_of_not_dvd _ _ _ hn, mul_zero]
    exact sum_eq_zero fun d h => (hn ((mem_filter.mp h).2.trans
      (Nat.mem_divisors.mp (mem_filter.mp h).1).1)).elim

private lemma coeff_squareDiv (n : ℕ) :
    coeff n squareDiv = ∑ d ∈ n.divisors with ¬4 ∣ d, (d : ℤ) := by
  have h := multiples n 1 4 (by decide)
  simp only [pow_one, Nat.cast_ofNat] at h
  rw [squareDiv, map_sub, ← expand_mul, coeff_ofNat_mul, coeff_sig,
    ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  change _ - 4 * coeff n (expand 4 (by decide) (sig 1)) = _
  rw [← h, sub_eq_iff_eq_add', sum_filter_add_sum_filter_not]

private lemma coeff_finite_four {α : Type} [Fintype α] (F : PowerSeries ℤ) (f : α → ℕ)
    (n : ℕ) (h : ∀ i ≤ n, coeff i F = coeff i (∑ a, (X : PowerSeries ℤ) ^ f a)) :
    coeff n (F ^ 4) = (Fintype.card {t : Fin 4 → α // ∑ i, f (t i) = n} : ℤ) := by
  have hp (k i : ℕ) (hi : i ≤ n) : coeff i (F ^ k) =
      coeff i ((∑ a, (X : PowerSeries ℤ) ^ f a) ^ k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine sum_congr rfl ?_
      rintro ⟨a, b⟩ hab
      have he : a + b = i := mem_antidiagonal.mp hab
      dsimp only
      rw [ih a (by omega), h b (by omega)]
  rw [hp 4 n le_rfl, Fintype.sum_pow, map_sum]
  simp only [prod_pow_eq_pow_sum, coeff_X_pow]
  simp [Fintype.card_subtype, eq_comm]

private def tri (j : ℕ) := j * (j + 1) / 2

private lemma tri_ge (j : ℕ) : j ≤ tri j := by
  rw [tri, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  nlinarith [Nat.le_mul_self j]

private lemma tri_four (n : ℕ) :
    coeff n (triangularThetaSeries ^ 4) = (σ 1 (2 * n + 1) : ℤ) := by
  rw [coeff_finite_four _ (fun j : Fin (n + 1) => tri j.val) n]
  · unfold tri
    rw [four_triangular_numbers_eq_divisor_sum, ArithmeticFunction.sigma_one_apply]
  intro i hi
  rw [map_sum, Fin.sum_univ_eq_sum_range (f := fun j => coeff i ((X : PowerSeries ℤ) ^ tri j))]
  simp only [coeff_X_pow, sum_boole, triangularThetaSeries, coeff_mk]
  have he : ((range (i + 1)).filter fun j => j * (j + 1) / 2 = i) =
      ((range (n + 1)).filter fun j => i = tri j) := by
    ext j
    have h := tri_ge j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, he⟩; exact ⟨by omega, he.symm⟩
    · rintro ⟨_, he⟩; exact ⟨by omega, he.symm⟩
  rw [he]

private lemma theta_four : squareThetaSeries ^ 4 = 1 + 8 * squareDiv := by
  ext n
  by_cases hn : n = 0
  · subst n
    rw [map_add, coeff_ofNat_mul, coeff_squareDiv, coeff_one,
      coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
      coeff_squareThetaSeries_small.1]; simp
  let s := Icc (-(n : ℤ)) n
  let f (z : s) := z.val.natAbs ^ 2
  have hf (z : s) : (f z : ℤ) = z.val ^ 2 := by simp [f, sq_abs]
  have h (i : ℕ) (hi : i ≤ n) : coeff i squareThetaSeries =
      coeff i (∑ a, (X : PowerSeries ℤ) ^ f a) := by
    rw [map_sum]
    change _ = ∑ a : s, coeff i ((X : PowerSeries ℤ) ^ a.val.natAbs ^ 2)
    rw [← sum_subtype s (fun _ => Iff.rfl) (fun z => coeff i ((X : PowerSeries ℤ) ^ z.natAbs ^ 2))]
    simp only [coeff_X_pow, sum_boole, squareThetaSeries, coeff_mk]
    congr 2
    ext z
    have hz : i = z.natAbs ^ 2 ↔ z ^ 2 = (i : ℤ) := by
      rw [← Nat.cast_inj (R := ℤ), Nat.cast_pow, Int.natCast_natAbs, sq_abs, eq_comm]
    simp only [s, mem_filter, mem_Icc, hz]
    have := Int.natAbs_le_self_sq z
    rw [Int.natCast_natAbs, abs_le] at this
    omega
  have he (x : Fin 4 → s) : (∑ i, f (x i)) = n ↔
      (fun i => (x i).val) ∈ SumSquares.solutions 4 n := by
    rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, SumSquares.mem_solutions, dotProduct]
    simp only [hf, pow_two]
  have hb (x : SumSquares.solutions 4 n) (i : Fin 4) : x.val i ∈ s := by
    rw [show s = _ from rfl, mem_Icc, ← abs_le]
    apply (show |x.val i| ≤ x.val i ^ 2 by simpa using Int.natAbs_le_self_sq (x.val i)).trans
    rw [← SumSquares.mem_solutions.mp x.property, dotProduct, pow_two]
    exact single_le_sum (fun j _ => mul_self_nonneg (x.val j)) (mem_univ i)
  let e : {t : Fin 4 → s // ∑ i, f (t i) = n} ≃ SumSquares.solutions 4 n :=
    { toFun := fun x => ⟨fun i => (x.val i).val, (he x.val).mp x.property⟩
      invFun := fun y => ⟨fun i => ⟨y.val i, hb y i⟩, (he _).mpr y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [coeff_finite_four _ f n h, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Nat.card_coe_set_eq, ← SumSquares.representationNumber, SumSquares.representationNumber_four n
      (Nat.pos_of_ne_zero hn), map_add, coeff_one, ite_eq_right hn, zero_add, coeff_ofNat_mul,
      coeff_squareDiv, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]

private lemma tri_eight (n : ℕ) :
    coeff n (triangularThetaSeries ^ 8) = coeff (n + 1) (oddSeries 3) := by
  have he : odds = X * dbl (triangularThetaSeries ^ 4) := by
    ext i
    rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, odds_even]
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, coeff_succ_X_mul,
          coeff_expand_of_not_dvd _ _ _ (by omega)]
    · rw [odds_odd, coeff_succ_X_mul, coeff_expand_mul, tri_four]
  have h := congrArg (coeff (2 * (n + 1))) odds_sq
  rw [he, mul_pow, ← map_pow, ← pow_mul, coeff_expand_mul,
    show 2 * (n + 1) = 2 * n + 2 by omega, coeff_X_pow_mul, coeff_expand_mul] at h
  exact h

private lemma theta_eight : (alt squareThetaSeries) ^ 8 = 1 - 16 * (sig 3 - 16 * dbl (sig 3)) := by
  have he : squareThetaSeries ^ 8 =
      1 + 16 * (sig 3 - 2 * dbl (sig 3) + 16 * dbl (dbl (sig 3))) := by
    rw [← squareDiv_sq, show 8 = 4 * 2 from rfl, pow_mul, theta_four]; ring
  have ht : alt (sig 3 - 2 * dbl (sig 3) + 16 * dbl (dbl (sig 3))) =
      -(sig 3 - 16 * dbl (sig 3)) := by
    ext n
    rw [coeff_rescale]
    simp only [map_add, map_sub, map_neg, coeff_ofNat_mul]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ho
    · have h := odd_double 3 m
      rw [odd_eq, map_sub, map_sub, coeff_expand_mul] at h
      rw [← two_mul, coeff_expand_mul, coeff_expand_mul, Even.neg_one_pow (even_two_mul m)]
      linarith only [h]
    · have hn : ¬ 2 ∣ n := by rw [Nat.odd_iff] at ho; omega
      rw [ho.neg_one_pow, coeff_expand_of_not_dvd _ _ _ hn, coeff_expand_of_not_dvd _ _ _ hn]
      ring
  rw [← map_pow, he, map_add, map_one, map_mul, map_ofNat, ht]; ring

private def bar (m : ℕ) : ℤ := ∑ d ∈ m.divisors with Odd (m / d), (d : ℤ) ^ 3
private def tilde (m : ℕ) : ℤ := ∑ d ∈ m.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) ^ 3
private def S (m : ℕ) : ℤ := (σ 1 m : ℤ) - 4 * (if 4 ∣ m then (σ 1 (m / 4) : ℤ) else 0)

private lemma coeff_bar (n : ℕ) : coeff n (oddSeries 3) = bar n := by
  rw [oddSeries, coeff_mk, pairs, sum_filter, bar, sum_filter]
  exact Nat.sum_divisorsAntidiagonal (fun d x => if Odd x then (d : ℤ) ^ 3 else 0)

private lemma coeff_tilde (n : ℕ) : coeff n (sig 3 - 16 * dbl (sig 3)) = tilde n := by
  have h := multiples n 3 2 (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reducePow, Int.reducePow] at h
  rw [map_sub, coeff_ofNat_mul, coeff_sig, ArithmeticFunction.sigma_apply, Nat.cast_sum,
    show 16 * coeff n (dbl (sig 3)) = 2 * ∑ d ∈ n.divisors with 2 ∣ d, (d : ℤ) ^ 3 by
      rw [h]; ring, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_pow]
  split_ifs with h
  · rw [(show Odd (d - 1) from Nat.odd_iff.mpr (by omega)).neg_one_pow]; ring
  · rw [(show Even (d - 1) from Nat.even_iff.mpr (by omega)).neg_one_pow]; ring

private lemma coeff_S (n : ℕ) : coeff n squareDiv = S n := by
  rw [squareDiv, ← expand_mul, map_sub, coeff_ofNat_mul, coeff_expand, coeff_sig, coeff_sig]
  rfl

private lemma power_sum (A : PowerSeries ℤ) (k v n : ℕ) (hk : k ≠ 0) (hv : v ≠ 0) :
    ∑ i ∈ range (n + 1), (((k : ℤ) + 1) * i - n) * coeff i (A ^ v) *
      coeff (n - i) (A ^ (k * v)) = 0 := by
  let B := PowerSeries.map (Int.castRingHom ℚ) A
  have ht := power_coeff_convolution_pow B (k * v) v (mul_ne_zero hk hv) hv n
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hv)] at ht
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, ← neg_zero, ← ht, ← sum_neg_distrib, Int.cast_sum]
  refine sum_congr rfl ?_
  intro i _
  simp only [B, ← map_pow, coeff_map, Int.coe_castRingHom, Int.cast_mul, Int.cast_sub,
    Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring

private lemma recurrence (A : PowerSeries ℤ) (hA : coeff 0 A = 1) (k n : ℕ) (hk : k ≠ 0) :
    (n : ℤ) * coeff n (A ^ k) = ∑ i ∈ Icc 1 n,
      (((k : ℤ) + 1) * i - n) * coeff i A * coeff (n - i) (A ^ k) := by
  have h := power_sum A k 1 n hk one_ne_zero
  rw [show range (n + 1) = insert 0 (Icc 1 n) by ext; simp; omega,
    sum_insert (by simp)] at h
  simp only [pow_one, Nat.cast_zero, mul_one, mul_zero, zero_sub, hA, Nat.sub_zero, neg_mul] at h
  exact (neg_add_eq_zero.mp h)

-- Compress a sum supported on the positive values of an increasing sequence.
private lemma sparse (f : ℕ → ℕ) (hf : Function.Injective f) (hf0 : f 0 = 0)
    (hge : ∀ j, j ≤ f j) (n N : ℕ) (hN : n ≤ N) (a b : ℕ → ℤ)
    (ha : ∀ i ∈ Icc 1 n, (¬ ∃ j, f j = i) → a i = 0)
    (hb : ∀ j ∈ Icc 1 N, f j ≤ n → a (f j) = b j)
    (hz : ∀ j ∈ Icc 1 N, n < f j → b j = 0) :
    ∑ i ∈ Icc 1 n, a i = ∑ j ∈ Icc 1 N, b j := by
  let t := (Icc 1 N).filter fun j => f j ≤ n
  have hs : t.image f ⊆ Icc 1 n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨hj, hle⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1.trans (hge j), hle⟩
  rw [← sum_subset hs (f := a) (by
    intro i hi hnot
    apply ha i hi
    rintro ⟨j, rfl⟩
    have hi' := mem_Icc.mp hi
    have hj : j ≠ 0 := by rintro rfl; omega
    exact hnot (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hj, (hge j).trans (hi'.2.trans hN)⟩, hi'.2⟩, rfl⟩)),
    sum_image hf.injOn]
  trans ∑ j ∈ t, b j
  · exact sum_congr rfl fun j hj => hb j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  · exact sum_subset (filter_subset ..) fun j hj hnot => hz j hj
      (lt_of_not_ge fun h => hnot (mem_filter.mpr ⟨hj, h⟩))

private lemma tri_rec (k n N : ℕ) (hk : k ≠ 0) (hN : n ≤ N) (F : ℕ → ℤ)
    (hF : ∀ i, coeff i (triangularThetaSeries ^ k) = F i) :
    (n : ℤ) * F n = ∑ j ∈ Icc 1 N,
      (((k : ℤ) + 1) * tri j - n) * (if tri j ≤ n then F (n - tri j) else 0) := by
  rw [← hF n, recurrence _ coeff_triangularThetaSeries_small.1 _ _ hk]
  have hi : StrictMono tri := by
    apply strictMono_nat_of_lt_succ
    intro j
    simp only [tri]
    have : j * (j + 1) + 2 ≤ (j + 1) * (j + 1 + 1) := by nlinarith
    omega
  apply sparse tri hi.injective rfl tri_ge n N hN
  · intro i _ h
    have hn : i ∉ (range (i + 1)).image (fun j => j * (j + 1) / 2) := by
      intro hm
      obtain ⟨j, _, he⟩ := mem_image.mp hm
      exact h ⟨j, he⟩
    rw [coeff_triangularThetaSeries, ite_eq_right hn]; ring
  · intro j _ h
    have hm : tri j ∈ (range (tri j + 1)).image (fun j => j * (j + 1) / 2) :=
      mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le (tri_ge j)), rfl⟩
    rw [coeff_triangularThetaSeries, ite_eq_left hm, mul_one, hF, ite_eq_left h]
  · intro j _ h; rw [ite_eq_right h.not_ge, mul_zero]

private lemma sq_rec (A : PowerSeries ℤ) (hA : coeff 0 A = 1) (k n : ℕ) (hk : k ≠ 0)
    (hn : 0 < n) (c : ℤ) (F e : ℕ → ℤ) (hF : F 0 = 0)
    (hf : ∀ i, coeff i (A ^ k) = (if i = 0 then 1 else 0) + c * F i)
    (he : ∀ j, 0 < j → coeff (j ^ 2) A = 2 * e j)
    (hz : ∀ i, 0 < i → ¬IsSquare i → coeff i A = 0) :
    c * ((n : ℤ) * F n - 2 * ∑ j ∈ Icc 1 n,
      e j * (((k : ℤ) + 1) * (j : ℤ) ^ 2 - n) * F (n - j ^ 2)) =
      (k : ℤ) * n * coeff n A := by
  have h := recurrence A hA k n hk
  simp_rw [hf, mul_add, sum_add_distrib] at h
  rw [ite_eq_right hn.ne', mul_zero, zero_add, sum_eq_single_of_mem n (mem_Icc.mpr ⟨hn, le_rfl⟩)
    (fun i hi hin => by
      have : n - i ≠ 0 := by have := mem_Icc.mp hi; omega
      rw [ite_eq_right this, mul_zero]), Nat.sub_self, ite_eq_left rfl, mul_one] at h
  have hs : (∑ i ∈ Icc 1 n, (((k : ℤ) + 1) * i - n) * coeff i A * (c * F (n - i))) =
      c * (2 * ∑ j ∈ Icc 1 n, e j * (((k : ℤ) + 1) * (j : ℤ) ^ 2 - n) * F (n - j ^ 2)) := by
    rw [mul_sum, mul_sum]
    apply sparse (· ^ 2) (by intro a b h; exact Nat.pow_left_injective (by decide : 2 ≠ 0) h)
      (by decide) (fun j => by simpa [sq] using Nat.le_mul_self j) n n le_rfl
    · intro i hi hi'
      have hn' : ¬ IsSquare i := by rintro ⟨j, rfl⟩; exact hi' ⟨j, sq j⟩
      rw [hz i (mem_Icc.mp hi).1 hn']; ring
    · intro j hj _; rw [he j (mem_Icc.mp hj).1, Nat.cast_pow]; ring
    · intro j _ hj; rw [Nat.sub_eq_zero_of_le hj.le, hF]; ring
  rw [hs] at h
  linear_combination h

private lemma thetaCoeff (i : ℕ) (hi : 0 < i) :
    coeff i squareThetaSeries = if IsSquare i then 2 else 0 := by
  have h : i ∈ (Icc 1 i).image (fun j => j ^ 2) ↔ IsSquare i := by
    constructor
    · rintro hm
      obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      exact ⟨j, sq j⟩
    · rintro ⟨j, rfl⟩
      exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hi.ne'),
        Nat.le_mul_self j⟩, sq j⟩
  simp only [coeff_squareThetaSeries, ite_eq_right hi.ne', h]

private lemma theta_four_coeff (n : ℕ) :
    coeff n (squareThetaSeries ^ 4) = (if n = 0 then 1 else 0) + 8 * S n := by
  rw [theta_four, map_add, coeff_one, coeff_ofNat_mul, coeff_S]

private lemma theta_eight_coeff (n : ℕ) :
    coeff n ((alt squareThetaSeries) ^ 8) = (if n = 0 then 1 else 0) + -16 * tilde n := by
  rw [theta_eight, map_sub, coeff_one, coeff_ofNat_mul, coeff_tilde]; ring

private lemma first (n : ℕ) : 2 * (n : ℤ) * (σ 1 (2 * n + 1) : ℤ) =
    ∑ j ∈ Icc 1 n, (5 * (j : ℤ) * (j + 1) - 2 * n) * (σ 1 (2 * n + 1 - j * (j + 1)) : ℤ) := by
  have h := tri_rec 4 n n (by decide) le_rfl _ tri_four
  rw [mul_assoc, h, mul_sum]
  refine sum_congr rfl ?_
  intro j _
  have he : 2 * tri j = j * (j + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
  split_ifs with hj
  · rw [show 2 * n + 1 - j * (j + 1) = 2 * (n - tri j) + 1 by omega]
    have hi : 2 * (tri j : ℤ) = (j : ℤ) * (j + 1) := by exact_mod_cast he
    push_cast
    linear_combination 5 * (σ 1 (2 * (n - tri j) + 1) : ℤ) * hi
  · simp [show 2 * n + 1 - j * (j + 1) = 0 by omega]

private lemma second (n : ℕ) (hn : 0 < n) : (n : ℤ) * S n - 2 * ∑ j ∈ Icc 1 n,
    (5 * (j : ℤ) ^ 2 - n) * S (n - j ^ 2) = if IsSquare n then (n : ℤ) else 0 := by
  have h := sq_rec squareThetaSeries coeff_squareThetaSeries_small.1 4 n (by decide) hn 8 S
    (fun _ => 1) (by simp [S]) theta_four_coeff (by
      intro j hj
      rw [thetaCoeff _ (by positivity),
        ite_eq_left (show IsSquare (j ^ 2) from ⟨j, sq j⟩), mul_one])
    (fun i hi h => by rw [thetaCoeff i hi, ite_eq_right h])
  rw [thetaCoeff n hn] at h
  norm_num only [Nat.cast_ofNat, Int.reduceAdd, one_mul] at h
  split_ifs at h ⊢ <;> linarith only [h]

private lemma third (n : ℕ) : (n : ℤ) * bar (n + 1) =
    ∑ j ∈ Icc 1 (n + 1), (9 * (tri j : ℤ) - n) * bar (n + 1 - tri j) := by
  have h := tri_rec 8 n (n + 1) (by decide) (by omega) (fun i => bar (i + 1))
    (by intro i; rw [tri_eight, coeff_bar])
  rw [h]
  refine sum_congr rfl ?_
  intro j _
  split_ifs with hj
  · rw [show n + 1-tri j = n-tri j + 1 by omega]; norm_num
  · simp [show n + 1-tri j = 0 by omega, bar]

private lemma fourth (n : ℕ) (hn : 0 < n) : (n : ℤ) * tilde n - 2 * ∑ j ∈ Icc 1 n,
    (-1) ^ j * (9 * (j : ℤ) ^ 2 - n) * tilde (n - j ^ 2) =
    if IsSquare n then (-1) ^ (n - 1) * (n : ℤ) else 0 := by
  have h0 : coeff 0 (alt squareThetaSeries) = 1 := by
    rw [coeff_rescale, coeff_squareThetaSeries_small.1, pow_zero, mul_one]
  have h := sq_rec (alt squareThetaSeries) h0 8 n (by decide) hn (-16) tilde
    (fun j => (-1) ^ j) (by simp [tilde])
    theta_eight_coeff (by
      intro j hj
      rw [coeff_rescale, thetaCoeff _ (by positivity),
        ite_eq_left (show IsSquare (j ^ 2) from ⟨j, sq j⟩), mul_comm]
      congr 1
      exact neg_one_pow_congr (by simp [sq, Nat.even_mul]))
    (fun i hi h => by rw [coeff_rescale, thetaCoeff i hi, ite_eq_right h, mul_zero])
  rw [coeff_rescale, thetaCoeff n hn, show (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n - 1)) by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_neg_one]] at h
  norm_num only [Nat.cast_ofNat, Int.reduceAdd] at h
  split_ifs at h ⊢ <;> linarith only [h]

private lemma fifth (n : ℕ) :
    ∑ j ∈ range (n + 2), (3 * (j : ℤ) - n) * (σ 1 (2 * j + 1) : ℤ) * bar (n + 1 - j) = 0 := by
  rw [sum_range_succ]
  have h := power_sum triangularThetaSeries 2 4 n (by decide) (by decide)
  rw [show n + 1 - (n + 1) = 0 by omega, show bar 0 = 0 by simp [bar], mul_zero, add_zero,
    ← h]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [tri_four, show 2 * 4 = 8 by decide, tri_eight, coeff_bar,
    show n + 1 - j = n - j + 1 by omega]
  norm_num

private lemma sixth (n : ℕ) (hn : 0 < n) :
    (n : ℤ) * (tilde n + (-1) ^ n * S n) =
      8 * ∑ j ∈ Ioo 0 n, (3 * (j : ℤ) - n) * (-1) ^ j * S j * tilde (n - j) := by
  have h := power_sum (alt squareThetaSeries) 2 4 n (by decide) (by decide)
  rw [sum_range_succ, show range n = insert 0 (Ioo 0 n) by ext; simp; omega,
    sum_insert (by simp)] at h
  have hs : (∑ j ∈ Ioo 0 n,
      (3 * (j : ℤ) - n) * coeff j ((alt squareThetaSeries) ^ 4) *
        coeff (n - j) ((alt squareThetaSeries) ^ 8)) =
      -128 * ∑ j ∈ Ioo 0 n, (3 * (j : ℤ) - n) * (-1) ^ j * S j * tilde (n - j) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨ha, hb⟩ := mem_Ioo.mp hj
    rw [← map_pow, coeff_rescale, theta_four_coeff, theta_eight_coeff, ite_eq_right ha.ne',
      ite_eq_right (show n - j ≠ 0 by omega)]; ring
  norm_num only [Nat.cast_ofNat, Int.reduceAdd, Nat.reduceMul] at h
  rw [hs, theta_eight_coeff, theta_eight_coeff, ← map_pow, coeff_rescale,
    theta_four_coeff, coeff_rescale, theta_four_coeff] at h
  simp only [Nat.sub_self, Nat.sub_zero, ite_true, ite_eq_right hn.ne',
    show S 0 = 0 by simp [S], show tilde 0 = 0 by simp [tilde], pow_zero] at h
  linarith only [h]

end
end GlaisherPower

local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)
local notation "σdiv" k:max m:max => (if k ∣ m then ((σ 1 (m / k) : ℕ) : ℤ) else 0)
local notation "σbar₃" m:max => ∑ d ∈ Nat.divisors m with Odd (m / d), (d : ℤ) ^ 3
local notation "σtilde₃" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (d - 1) * (d : ℤ) ^ 3

/-- **Six divisor-function identities from the power recursion lemma.** Let $n \ge 1$ be a
natural number. Write $\sigma(m)$ for the sum of the positive divisors of $m$,
$\bar\sigma_3(m) = \sum_{d \mid m,\ m/d \text{ odd}} d^3$,
$\tilde\sigma_3(m) = \sum_{d \mid m} (-1)^{d-1} d^3$ and $S(m) = \sigma(m) - 4\sigma(m/4)$, where
$\sigma(m/4) = 0$ unless $4 \mid m$; all of these are $0$ at every integer $m \le 0$. Then
$2n\,\sigma(2n+1) = \sum_{j=1}^{n} (5j(j+1) - 2n)\,\sigma(2n+1-j(j+1))$; the number
$n\,S(n) - 2\sum_{j=1}^{n} (5j^2 - n)\,S(n-j^2)$ is $n$ if $n$ is a perfect square and $0$
otherwise;
$n\,\bar\sigma_3(n+1) = \sum_{j=1}^{n+1} (9j(j+1)/2 - n)\,\bar\sigma_3(n+1-j(j+1)/2)$; the
number $n\,\tilde\sigma_3(n) - 2\sum_{j=1}^{n} (-1)^j (9j^2 - n)\,\tilde\sigma_3(n-j^2)$ is
$(-1)^{n-1} n$ if $n$ is a perfect square and $0$ otherwise;
$\sum_{j=0}^{n+1} (3j - n)\,\sigma(2j+1)\,\bar\sigma_3(n+1-j) = 0$; and
$n\,(\tilde\sigma_3(n) + (-1)^n S(n)) =
8\sum_{j=1}^{n-1} (3j - n)(-1)^j S(j)\,\tilde\sigma_3(n-j)$.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 19
(`jis-2024-24.1.6-thm-19`). -/
public theorem glaisher_power_recursion_divisor_identities (n : ℕ) (hn : 0 < n) :
    2 * (n : ℤ) * σ₁ (2 * n + 1) = ∑ j ∈ Finset.Icc 1 n,
      (5 * (j : ℤ) * (j + 1) - 2 * n) * σ₁ (2 * n + 1 - j * (j + 1)) ∧
    (n : ℤ) * ((σ₁ n) - 4 * σdiv 4 n) - 2 * ∑ j ∈ Finset.Icc 1 n,
      (5 * (j : ℤ) ^ 2 - n) * ((σ₁ (n - j ^ 2)) - 4 * σdiv 4 (n - j ^ 2)) =
      (if IsSquare n then (n : ℤ) else 0) ∧
    (n : ℤ) * σbar₃ (n + 1) = ∑ j ∈ Finset.Icc 1 (n + 1),
      (9 * (((j * (j + 1) / 2 : ℕ)) : ℤ) - n) * σbar₃ (n + 1 - j * (j + 1) / 2) ∧
    (n : ℤ) * (σtilde₃ n) - 2 * ∑ j ∈ Finset.Icc 1 n,
      (-1) ^ j * (9 * (j : ℤ) ^ 2 - n) * σtilde₃ (n - j ^ 2) =
      (if IsSquare n then (-1) ^ (n - 1) * (n : ℤ) else 0) ∧
    ∑ j ∈ Finset.range (n + 2), (3 * (j : ℤ) - n) * (σ₁ (2 * j + 1)) * σbar₃ (n + 1 - j) = 0 ∧
    (n : ℤ) * ((σtilde₃ n) + (-1) ^ n * ((σ₁ n) - 4 * σdiv 4 n)) =
      8 * ∑ j ∈ Finset.Ioo 0 n,
        (3 * (j : ℤ) - n) * (-1) ^ j * ((σ₁ j) - 4 * σdiv 4 j) * σtilde₃ (n - j) :=
  ⟨GlaisherPower.first n, GlaisherPower.second n hn, GlaisherPower.third n,
    GlaisherPower.fourth n hn, GlaisherPower.fifth n, GlaisherPower.sixth n hn⟩

end MetaMathlibExt
