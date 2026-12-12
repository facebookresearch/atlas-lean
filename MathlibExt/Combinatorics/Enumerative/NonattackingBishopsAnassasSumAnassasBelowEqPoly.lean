/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Smeval
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEq
import MathlibExt.Combinatorics.Enumerative.StirlingDescPochhammer

/-!
# Polynomial formula for the number of nonattacking anassas

This module proves `sum_anassasBelow_eq_poly`: the total number of nonattacking anassas on a
square board is a polynomial in the board size, with the stated coefficients.

Statements from Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and
Anassas*, Journal of Integer Sequences 28 (2025), Article 25.8.6 (preprint arXiv:2411.16492).
-/

namespace MetaMathlibExt

open Finset Polynomial

private theorem vandermonde_nat (a b n : ℕ) :
    (a + b).choose n = ∑ c ∈ range (n + 1), a.choose c * b.choose (n - c) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem vandermonde_Q (a b n : ℕ) :
    ((a + b).choose n : ℚ)
      = ∑ c ∈ range (n + 1), (a.choose c : ℚ) * (b.choose (n - c) : ℚ) := by
  have h := vandermonde_nat a b n
  have h2 := congrArg (fun n : ℕ => (n : ℚ)) h
  push_cast at h2
  exact h2

private theorem trinomial_cast (n k s : ℕ) (h : s ≤ k) :
    (n.choose k : ℚ) * (k.choose s : ℚ)
      = (n.choose s : ℚ) * ((n - s).choose (k - s) : ℚ) := by
  exact_mod_cast Nat.choose_mul h

private theorem prod_range_sub_eq_factorial_mul_choose (X j : ℕ) :
    (∏ t ∈ range j, ((X : ℚ) - t)) = (j.factorial : ℚ) * (X.choose j : ℚ) := by
  rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private theorem inner_sum_eq (m k j p c : ℕ) (hc : p + k - j ≤ c) (hcp : c ≤ k + p)
    (hjpk : j ≤ p + k) :
    (∑ b ∈ range (j + 1),
      (p.choose b : ℚ) * (k.choose (j - b) : ℚ) *
        ((m.choose c : ℚ) * (b.choose (k + p - c) : ℚ)))
    = (m.choose c : ℚ) *
      ((p.choose (k + p - c) : ℚ) * (c.choose (c - (p + k - j)) : ℚ)) := by
  have hrj : k + p - c ≤ j := by omega
  have hsplit : j + 1 = (k + p - c) + (j + 1 - (k + p - c)) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : (∑ b ∈ range (k + p - c),
      (p.choose b : ℚ) * (k.choose (j - b) : ℚ) *
        ((m.choose c : ℚ) * (b.choose (k + p - c) : ℚ))) = 0 := by
    apply sum_eq_zero
    intro b hb
    have hlt : b < k + p - c := mem_range.mp hb
    have hz : (b.choose (k + p - c) : ℚ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    simp [hz]
  rw [hzero, zero_add]
  have hlen : j + 1 - (k + p - c) = j - (k + p - c) + 1 := by omega
  rw [hlen]
  have hterm : ∀ u ∈ range (j - (k + p - c) + 1),
      (p.choose (k + p - c + u) : ℚ) * (k.choose (j - (k + p - c + u)) : ℚ) *
        ((m.choose c : ℚ) * ((k + p - c + u).choose (k + p - c) : ℚ))
      = (m.choose c : ℚ) *
        ((p.choose (k + p - c) : ℚ) *
          (((p - (k + p - c)).choose u : ℚ) * (k.choose (j - (k + p - c) - u) : ℚ))) := by
    intro u _
    have htri := trinomial_cast p (k + p - c + u) (k + p - c) (by omega)
    have hsub : k + p - c + u - (k + p - c) = u := by omega
    rw [hsub] at htri
    have hsub2 : j - (k + p - c + u) = j - (k + p - c) - u := by omega
    rw [hsub2]
    linear_combination
      ((k.choose (j - (k + p - c) - u) : ℚ) * (m.choose c : ℚ)) * htri
  trans ∑ u ∈ range (j - (k + p - c) + 1),
    (m.choose c : ℚ) *
      ((p.choose (k + p - c) : ℚ) *
        (((p - (k + p - c)).choose u : ℚ) * (k.choose (j - (k + p - c) - u) : ℚ)))
  · exact sum_congr rfl hterm
  · rw [← mul_sum, ← mul_sum]
    have hv := vandermonde_Q (p - (k + p - c)) k (j - (k + p - c))
    by_cases hrp : k + p - c ≤ p
    · congr 1
      congr 1
      rw [← hv]
      have e1 : p - (k + p - c) + k = c := by omega
      have e2 : j - (k + p - c) = c - (p + k - j) := by omega
      rw [e1, e2]
    · have hgt : p < k + p - c := by omega
      have hz : (p.choose (k + p - c) : ℚ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
      simp [hz]

private theorem choose_mul_choose_eq_sum (m k j p : ℕ) (hjk : j ≤ k) (hkm : k ≤ m) :
    (m.choose (p + k - j) : ℚ) * ((m - k + j).choose j : ℚ)
    = ∑ b ∈ range (j + 1),
      (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (((m + b).choose (k + p) : ℕ) : ℚ) := by
  have hjpk : j ≤ p + k := by omega
  have hstep1 : (∑ b ∈ range (j + 1),
        (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (((m + b).choose (k + p) : ℕ) : ℚ))
      = (∑ b ∈ range (j + 1), ∑ c ∈ range (k + p + 1),
        (p.choose b : ℚ) * (k.choose (j - b) : ℚ) *
          ((m.choose c : ℚ) * (b.choose (k + p - c) : ℚ))) := by
    apply sum_congr rfl
    intro b _
    have hv := vandermonde_Q m b (k + p)
    rw [hv, mul_sum]
  rw [hstep1, sum_comm]
  have htkp : p + k - j ≤ k + p := by omega
  have hsplit : k + p + 1 = (p + k - j) + (k + p + 1 - (p + k - j)) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : (∑ c ∈ range (p + k - j), ∑ b ∈ range (j + 1),
      (p.choose b : ℚ) * (k.choose (j - b) : ℚ) *
        ((m.choose c : ℚ) * (b.choose (k + p - c) : ℚ))) = 0 := by
    apply sum_eq_zero
    intro c hc
    apply sum_eq_zero
    intro b hb
    have hlt : b < k + p - c := by
      have hc' := mem_range.mp hc
      have hb' := mem_range.mp hb
      omega
    have hz : (b.choose (k + p - c) : ℚ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    simp [hz]
  rw [hzero, zero_add]
  have hlen : k + p + 1 - (p + k - j) = j + 1 := by omega
  rw [hlen]
  have hstepE : (∑ e ∈ range (j + 1), ∑ b ∈ range (j + 1),
        (p.choose b : ℚ) * (k.choose (j - b) : ℚ) *
          ((m.choose (p + k - j + e) : ℚ) * (b.choose (k + p - (p + k - j + e)) : ℚ)))
      = (∑ e ∈ range (j + 1),
        (m.choose (p + k - j) : ℚ) *
          ((p.choose (j - e) : ℚ) * ((m - (p + k - j)).choose e : ℚ))) := by
    apply sum_congr rfl
    intro e he
    have hecp : p + k - j + e ≤ k + p := by
      have he' := mem_range.mp he
      omega
    have hG := inner_sum_eq m k j p (p + k - j + e) (by omega) hecp hjpk
    rw [hG]
    have hr : k + p - (p + k - j + e) = j - e := by
      have he' := mem_range.mp he
      omega
    have hct : p + k - j + e - (p + k - j) = e := by omega
    rw [hr, hct]
    have hsym : (p + k - j + e).choose e = (p + k - j + e).choose (p + k - j) := by
      have h := Nat.choose_symm (show p + k - j ≤ p + k - j + e by omega)
      rwa [show p + k - j + e - (p + k - j) = e by omega] at h
    rw [hsym]
    have htri := trinomial_cast m (p + k - j + e) (p + k - j) (by omega)
    rw [hct] at htri
    linear_combination (p.choose (j - e) : ℚ) * htri
  rw [hstepE, ← mul_sum]
  have hv := vandermonde_Q (m - (p + k - j)) p j
  rw [show (∑ e ∈ range (j + 1),
      (p.choose (j - e) : ℚ) * ((m - (p + k - j)).choose e : ℚ))
      = ∑ e ∈ range (j + 1),
        ((m - (p + k - j)).choose e : ℚ) * (p.choose (j - e) : ℚ) from
      sum_congr rfl (fun e _ => mul_comm _ _)]
  rw [← hv]
  by_cases htm : p + k - j ≤ m
  · have e : m - (p + k - j) + p = m - k + j := by omega
    rw [e]
  · have hgt : m < p + k - j := by omega
    have hz : (m.choose (p + k - j) : ℚ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
    simp [hz]

private theorem choose_eq_stirlingFirst_sum_Q (x : ℚ) (n : ℕ) :
    Ring.choose x n = ∑ d ∈ range (n + 1),
      (-1) ^ (n - d) / (n.factorial : ℚ) * (Nat.stirlingFirst n d : ℚ) * x ^ d := by
  have hpoly := descPochhammer_eq_sum_signedStirlingFirst n
  have heval := congrArg (fun p : Polynomial ℤ => p.smeval x) hpoly
  rw [Ring.choose_eq_smul, heval]
  have hdist : (∑ k ∈ range (n + 1), C (signedStirlingFirst n k) * X ^ k).smeval x
      = ∑ k ∈ range (n + 1), (C (signedStirlingFirst n k) * X ^ k).smeval x := by
    have h := map_sum (smeval.linearMap ℤ x)
      (fun k => C (signedStirlingFirst n k) * X ^ k) (range (n + 1))
    simpa only [smeval.linearMap_apply] using h
  have hsum : (∑ k ∈ range (n + 1), C (signedStirlingFirst n k) * X ^ k).smeval x
      = ∑ k ∈ range (n + 1), (signedStirlingFirst n k : ℚ) * x ^ k := by
    rw [hdist]
    refine sum_congr rfl fun k _ => ?_
    rw [smeval_C_mul, smeval_X_pow, zsmul_eq_mul]
  rw [hsum]
  simp only [smul_eq_mul, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [signedStirlingFirst_apply]
  push_cast
  ring

private theorem quasi_eq_binomial_sum_Q (x : ℚ) (k : ℕ) (a : ℕ → ℚ) :
    (∑ d ∈ range (2 * k + 1),
      (∑ i ∈ Icc d (2 * k),
        (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * a i) * x ^ d) =
      ∑ i ∈ range (2 * k + 1), Ring.choose x i * a i := by
  have hswap :
      (∑ d ∈ range (2 * k + 1), ∑ i ∈ Icc d (2 * k),
        (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * a i * x ^ d) =
      ∑ i ∈ range (2 * k + 1), ∑ d ∈ range (i + 1),
        (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * a i * x ^ d := by
    have hIcc (d : ℕ) : Icc d (2 * k) = Ico d (2 * k + 1) := by
      ext y
      simp only [mem_Icc, mem_Ico]
      omega
    have hrange : range (2 * k + 1) = Ico 0 (2 * k + 1) := Finset.range_eq_Ico _
    have hrange2 (i : ℕ) : range (i + 1) = Ico 0 (i + 1) := Finset.range_eq_Ico _
    calc (∑ d ∈ range (2 * k + 1), ∑ i ∈ Icc d (2 * k),
            (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * a i * x ^ d)
        = ∑ d ∈ Ico 0 (2 * k + 1), ∑ i ∈ Ico d (2 * k + 1),
            (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * a i * x ^ d := by
          rw [hrange]
          apply sum_congr rfl
          intro d _
          rw [hIcc d]
      _ = ∑ i ∈ Ico 0 (2 * k + 1), ∑ d ∈ Ico 0 (i + 1),
            (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * a i * x ^ d :=
          Finset.sum_Ico_Ico_comm 0 (2 * k + 1) _
      _ = ∑ i ∈ range (2 * k + 1), ∑ d ∈ range (i + 1),
            (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * a i * x ^ d := by
          rw [← hrange]
          apply sum_congr rfl
          intro i _
          rw [← hrange2 i]
  simp only [sum_mul]
  rw [hswap]
  refine sum_congr rfl fun i _ => ?_
  rw [choose_eq_stirlingFirst_sum_Q, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  ring

private theorem ward_extStirling (m k j : ℕ) (hj : j ≤ k) :
    (extStirlingSecond m ((m : ℤ) - k + j) : ℚ) =
      ∑ p ∈ range (k - j + 1),
        (twoAssocStirlingSecond (p + k - j) p : ℚ) * (m.choose (p + k - j) : ℚ) := by
  by_cases h : k - j ≤ m
  · have hward := stirlingSecond_sub_eq_sum_associated m (k - j) h
    have e2 : (m : ℤ) - k + j = ((m - (k - j) : ℕ) : ℤ) := by
      rw [Nat.cast_sub h, Nat.cast_sub hj]
      ring
    have hext : extStirlingSecond m ((m : ℤ) - k + j)
        = Nat.stirlingSecond m (m - (k - j)) := by
      rw [e2]
      exact extStirlingSecond_natCast m (m - (k - j))
    rw [hext]
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) hward
    push_cast at hcast
    rw [hcast]
    apply sum_congr rfl
    intro p _
    have eidx : k - j + p = p + k - j := by omega
    rw [eidx]
  · have hgt : m < k - j := by omega
    have hneg : (m : ℤ) - k + j < 0 := by omega
    have hLHS : extStirlingSecond m ((m : ℤ) - k + j) = 0 := by
      simp [extStirlingSecond, not_le.mpr hneg]
    rw [hLHS, Nat.cast_zero]
    symm
    apply sum_eq_zero
    intro p _
    have hlt : m < p + k - j := by omega
    have hz : (m.choose (p + k - j) : ℚ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    simp [hz]

private theorem per_piece_eq (m k j : ℕ) (hj : j ≤ k) :
    (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * (extStirlingSecond m ((m : ℤ) - k + j) : ℚ) *
      (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
      ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) =
    ∑ p ∈ range (k - j + 1), ∑ b ∈ range (j + 1), ∑ i ∈ range (k + p + 1),
      (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
        ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
        (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
        (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ) *
        (m.choose i : ℚ) := by
  by_cases hkm : k ≤ m
  · have hward := ward_extStirling m k j hj
    simp only [hward, mul_sum, sum_mul]
    apply sum_congr rfl
    intro p _
    have hfall : (∏ t ∈ range j, ((m : ℚ) - k + j - t))
        = (j.factorial : ℚ) * (((m - k + j).choose j : ℕ) : ℚ) := by
      have hcast : ((m - k + j : ℕ) : ℚ) = (m : ℚ) - k + j := by
        rw [Nat.cast_add, Nat.cast_sub hkm]
      rw [← hcast]
      exact prod_range_sub_eq_factorial_mul_choose (m - k + j) j
    rw [hfall]
    have h3 := choose_mul_choose_eq_sum m k j p hj hkm
    have hperB : ∀ b ∈ range (j + 1),
        (∑ i ∈ range (k + p + 1),
          (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
            ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
            (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
            (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ) *
            (m.choose i : ℚ))
        = (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
          ((2 : ℚ) ^ ((k : ℤ) - 2 * j) *
            ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ))) *
          ((p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (((m + b).choose (k + p) : ℕ) : ℚ)) := by
      intro b _
      have hv := vandermonde_Q m b (k + p)
      rw [hv, mul_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    have hperP : (∑ b ∈ range (j + 1), ∑ i ∈ range (k + p + 1),
          (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
            ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
            (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
            (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ) *
            (m.choose i : ℚ))
        = ∑ b ∈ range (j + 1),
          (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
            ((2 : ℚ) ^ ((k : ℤ) - 2 * j) *
              ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ))) *
            ((p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (((m + b).choose (k + p) : ℕ) : ℚ)) :=
      sum_congr rfl hperB
    rw [hperP]
    have h3s := congrArg (fun y : ℚ =>
      (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
        ((2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) +
            ((k - j + 1).choose j : ℚ))) * y) h3
    rw [mul_sum] at h3s
    rw [← h3s]
    ring
  · have hgt : m < k := by omega
    have hLHS0 : (∏ t ∈ range j, ((m : ℚ) - k + j - t)) *
        (extStirlingSecond m ((m : ℤ) - k + j) : ℚ) *
        (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
        ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) = 0 := by
      by_cases hmj : m + j < k
      · have hneg : (m : ℤ) - k + j < 0 := by omega
        simp [extStirlingSecond, not_le.mpr hneg]
      · have hmj' : k ≤ m + j := by omega
        have ht_lt : m + j - k < j := by omega
        have hfactor : ((m : ℚ) - k + j - ((m + j - k : ℕ) : ℚ)) = 0 := by
          have hc : ((m + j - k : ℕ) : ℚ) = (m : ℚ) + j - k := by
            rw [Nat.cast_sub (by omega : k ≤ m + j), Nat.cast_add]
          rw [hc]
          ring
        have hfall0 : (∏ t ∈ range j, ((m : ℚ) - k + j - t)) = 0 :=
          prod_eq_zero (mem_range.mpr ht_lt) hfactor
        simp [hfall0]
    have hRHS0 : (∑ p ∈ range (k - j + 1), ∑ b ∈ range (j + 1), ∑ i ∈ range (k + p + 1),
        (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
          (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
          (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ) *
          (m.choose i : ℚ)) = 0 := by
      apply sum_eq_zero
      intro p _
      apply sum_eq_zero
      intro b _
      apply sum_eq_zero
      intro i _
      by_cases hb1 : b ≤ p
      · by_cases hb2 : k + p - i ≤ b
        · by_cases hi : i ≤ m
          · exfalso
            omega
          · have hz : (m.choose i : ℚ) = 0 := by
              rw [Nat.choose_eq_zero_of_lt (by omega : m < i), Nat.cast_zero]
            simp [hz]
        · have hz : (b.choose (k + p - i) : ℚ) = 0 := by
            rw [Nat.choose_eq_zero_of_lt (by omega : b < k + p - i), Nat.cast_zero]
          simp [hz]
      · have hz : (p.choose b : ℚ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by omega : p < b), Nat.cast_zero]
        simp [hz]
    rw [hLHS0, hRHS0]

private def innerCoeff (k i : ℕ) : ℚ :=
  ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
    (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
      ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
      (j.factorial : ℚ) *
      ∑ p ∈ Icc (i - k) (k - j), (twoAssocStirlingSecond (p + k - j) p : ℚ) *
        ∑ b ∈ range (j + 1),
          (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ)

private def middleSum (m k : ℕ) : ℚ :=
  ∑ i ∈ range (2 * k + 1), (m.choose i : ℚ) * innerCoeff k i

private theorem middle_eq_target (m k : ℕ) :
    (∑ d ∈ range (2 * k + 1),
      (∑ i ∈ Icc d (2 * k),
        (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * innerCoeff k i) *
        (m : ℚ) ^ d) =
    middleSum m k := by
  have hQ := quasi_eq_binomial_sum_Q (m : ℚ) k (innerCoeff k)
  rw [hQ]
  simp only [middleSum]
  apply sum_congr rfl
  intro i _
  rw [Ring.choose_natCast]

private theorem reindex_sums (m k : ℕ) :
    (∑ j ∈ range ((k + 1) / 2 + 1), ∑ p ∈ range (k - j + 1), ∑ b ∈ range (j + 1),
      ∑ i ∈ range (k + p + 1),
        (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
          (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
          (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ) *
          (m.choose i : ℚ)) =
    (∑ i ∈ range (2 * k + 1), ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
      ∑ p ∈ Icc (i - k) (k - j), ∑ b ∈ range (j + 1),
        (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
          (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
          (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ) *
          (m.choose i : ℚ)) := by
  rw [sum_sigma', sum_sigma', sum_sigma', sum_sigma', sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨⟨⟨x.2, x.1.1.1⟩, x.1.1.2⟩, x.1.2⟩)
    (fun y => ⟨⟨⟨y.1.1.2, y.1.2⟩, y.2⟩, y.1.1.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨⟨j, p⟩, b⟩, i⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
    omega
  · rintro ⟨⟨⟨i, j⟩, p⟩, b⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
    omega
  · intro t _
    rfl
  · intro t _
    rfl

/-- **Polynomial formula for the number of nonattacking anassas.** For natural numbers $m$ and
$k$, let $A_S(m, k, p)$ be the number of nonattacking placements of $k$ anassas on the square
board $[1, m]^2$ with exactly $p$ of them strictly below the main diagonal, that is, the number
of $k$-element sets of squares $(i, j) \in [1, m]^2$ in which no two squares have the same $i$
or the same $i - j$ and exactly $p$ squares satisfy $j < i$. Then, in $\mathbb{Q}$,
$\sum_{p=0}^{k} A_S(m, k, p) = \sum_{d=0}^{2k} c_d m^d$ with
$$
c_d = \sum_{i=d}^{2k} \frac{(-1)^{i-d}}{i!} \left[ {i \atop d} \right]
\sum_{j=0}^{U(i,k)} \alpha(k, j) \sum_{p=L(i,k)}^{k-j} S_2(p+k-j, p)
\sum_{b=0}^{j} \binom{p}{b} \binom{k}{j-b} \binom{b}{k+p-i},
$$
where $\left[ {i \atop d} \right]$ is the unsigned Stirling number of the first kind, $S_2$ is
the 2-associated Stirling number of the second kind,
$\alpha(k, j) = 2^{k-2j} \left( \binom{k-j}{j-1} + \binom{k-j+1}{j} \right) j!$ with
$\binom{k-j}{-1} = 0$ and an integer exponent in $2^{k-2j}$,
$U(i, k) = \min(\lceil k/2 \rceil, 2k - i)$ and $L(i, k) = \max(0, i - k)$.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 16 (`jis-2025-25.8.6-thm-16`). -/
public theorem sum_anassasBelow_eq_poly (m k : ℕ) :
    (∑ p ∈ range (k + 1), (anassasBelow m k p : ℚ)) =
      ∑ d ∈ range (2 * k + 1),
        (∑ i ∈ Icc d (2 * k), (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
          ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
            (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
              ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
              (j.factorial : ℚ) *
              ∑ p ∈ Icc (i - k) (k - j), (twoAssocStirlingSecond (p + k - j) p : ℚ) *
                ∑ b ∈ range (j + 1),
                  (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ)) *
          (m : ℚ) ^ d
    := by
  rw [sum_anassasBelow_eq]
  have hfold : (∑ d ∈ range (2 * k + 1),
        (∑ i ∈ Icc d (2 * k), (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) *
          ∑ j ∈ range (min ((k + 1) / 2) (2 * k - i) + 1),
            (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
              ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
              (j.factorial : ℚ) *
              ∑ p ∈ Icc (i - k) (k - j), (twoAssocStirlingSecond (p + k - j) p : ℚ) *
                ∑ b ∈ range (j + 1),
                  (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ)) *
          (m : ℚ) ^ d)
      = (∑ d ∈ range (2 * k + 1),
        (∑ i ∈ Icc d (2 * k),
          (-1) ^ (i - d) / (i.factorial : ℚ) * (Nat.stirlingFirst i d : ℚ) * innerCoeff k i) *
          (m : ℚ) ^ d) := rfl
  rw [hfold, middle_eq_target m k]
  have hPJ : ∀ j ∈ range ((k + 1) / 2 + 1),
      (∏ t ∈ range j, ((m : ℚ) - k + j - t)) * (extStirlingSecond m ((m : ℤ) - k + j) : ℚ) *
        (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
        ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) =
      ∑ p ∈ range (k - j + 1), ∑ b ∈ range (j + 1), ∑ i ∈ range (k + p + 1),
        (2 : ℚ) ^ ((k : ℤ) - 2 * j) *
          ((if j = 0 then 0 else ((k - j).choose (j - 1) : ℚ)) + ((k - j + 1).choose j : ℚ)) *
          (j.factorial : ℚ) * (twoAssocStirlingSecond (p + k - j) p : ℚ) *
          (p.choose b : ℚ) * (k.choose (j - b) : ℚ) * (b.choose (k + p - i) : ℚ) *
          (m.choose i : ℚ) := by
    intro j hj
    exact per_piece_eq m k j (by have h := mem_range.mp hj; omega)
  have hflat1 := sum_congr rfl hPJ
  rw [hflat1, reindex_sums m k]
  simp only [middleSum, innerCoeff, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro b _
  ring

end MetaMathlibExt
