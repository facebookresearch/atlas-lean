/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1051.lean` (google-deepmind/formal-conjectures, commit
f3327090153c122768736095772cb698175ee31b):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries

/-!
# Main irrationality statement of Erdős Problem 1051

This module defines `MathlibExt.NumberTheory.ErdosProblem1051Wanted.GrowthCondition`,
`MathlibExt.NumberTheory.ErdosProblem1051Wanted.ErdosSeries`, and
`MathlibExt.NumberTheory.ErdosProblem1051Wanted.mainIrrationality`. The proof uses polynomial
bounds for the reciprocal-pair tails and record indices for normalized logarithms. A
finite-prefix argument handles integer sequences whose initial terms are nonpositive.

## Main results

- `MathlibExt.NumberTheory.ErdosProblem1051Wanted.mainIrrationality_holds`: every strictly
  increasing integer sequence satisfying the eventual normalized-root lower bound has an
  irrational reciprocal-pair sum, including sequences with nonpositive initial terms.

Source: K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging
series: a problem of Erdős and Graham, arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442,
published as Bull. London Math. Soc. 58 (2026), e70457, doi:10.1112/blms.70457; T. Feng et al.,
Semi-Autonomous Mathematics Discovery with Gemini: a case study on the Erdős problems,
arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401; Erdős Problems #1051,
https://www.erdosproblems.com/1051.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem1051Wanted

open Filter Finset
open scoped Topology

/-- An integer sequence satisfies the growth condition if its normalized roots
are eventually bounded below by some real constant strictly greater than one.
This formulation also includes sequences whose normalized roots tend to
`+∞`, which a real-valued conditional `liminf` cannot represent. -/
def GrowthCondition (a : ℕ → ℤ) : Prop :=
  ∃ c : ℝ, 1 < c ∧
    ∀ᶠ n in Filter.atTop, c ≤ (a n : ℝ) ^ (1 / 2 ^ n : ℝ)

/-- The series `∑ₙ 1 / (aₙ * aₙ₊₁)`. -/
noncomputable def ErdosSeries (a : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))

/-- The statement that rapidly growing integer sequences give irrational reciprocal-pair sums:
every strictly increasing integer sequence satisfying `GrowthCondition` has an irrational
`ErdosSeries`. -/
def mainIrrationality : Prop :=
  ∀ (a : ℕ → ℤ), StrictMono a → GrowthCondition a →
    Irrational (ErdosSeries a)

private lemma growth_log (a : ℕ → ℤ) (hm : StrictMono a)
    (hg : ∃ c : ℝ, 1 < c ∧ ∀ᶠ n in atTop, c ≤ (a n : ℝ) ^ (1 / 2 ^ n : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, 0 < (a n : ℝ) ∧ δ * 2 ^ n ≤ Real.log (a n) := by
  obtain ⟨c, hc, hg⟩ := hg
  have hp : ∃ N, 0 < a N := by
    by_contra h
    apply hm.not_bddAbove_range_of_isSuccArchimedean
    refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact le_of_not_gt (fun hn => h ⟨n, hn⟩)
  obtain ⟨N, hN⟩ := hp
  refine ⟨Real.log c, Real.log_pos hc, ?_⟩
  filter_upwards [hg, eventually_ge_atTop N] with n hn hnN
  have hpos : 0 < (a n : ℝ) := by exact_mod_cast lt_of_lt_of_le hN (hm.monotone hnN)
  refine ⟨hpos, ?_⟩
  have hl := Real.log_le_log (by linarith : 0 < c) hn
  rw [Real.log_rpow hpos] at hl
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
    (by simpa only [one_div_mul_eq_div] using hl)

private lemma polynomial_lower (a : ℕ → ℤ) (δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ᶠ n in atTop, 0 < (a n : ℝ) ∧ δ * 2 ^ n ≤ Real.log (a n)) :
    ∀ᶠ (n : ℕ) in atTop, ((n : ℝ) + 1) ^ 16 ≤ (a n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have he := ht.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < δ / 16))
  filter_upwards [hg, he] with n hn he
  have hnp : 0 < (n : ℝ) + 1 := by positivity
  apply (Real.log_le_log_iff (pow_pos hnp _) hn.1).mp
  rw [Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos hnp
  have hd := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp he
  norm_num at hl ⊢
  nlinarith [hn.2]

private lemma normalized_log_tendsto (a : ℕ → ℤ) (δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ᶠ n in atTop, δ * 2 ^ n ≤ Real.log (a n)) :
    Tendsto (fun n => Real.log (a n) / (15 / 8 : ℝ) ^ n) atTop atTop := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 16 / 15)).const_mul_atTop hδ
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [hg] with n hn
  have he : δ * (16 / 15 : ℝ) ^ n = δ * 2 ^ n / (15 / 8 : ℝ) ^ n := by
    rw [show (16 / 15 : ℝ) = 2 / (15 / 8) by norm_num, div_pow, mul_div_assoc]
  rw [he]
  exact div_le_div_of_nonneg_right hn (by positivity)

private lemma record_index (μ : ℕ → ℝ) (hμ : Tendsto μ atTop atTop) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ i ≤ n, μ i ≤ μ (n + 1) := by
  obtain ⟨j, hj, hjmax⟩ := (range (N + 1)).exists_max_image μ (by simp)
  obtain ⟨k, hk⟩ := (hμ.eventually_gt_atTop (μ j)).exists
  obtain ⟨m, hm, hmmax⟩ := (range (k + 1)).exists_max_image μ (by simp)
  have hkm : μ k ≤ μ m := hmmax k (by simp)
  have hmN : N < m := by
    by_contra h
    have hle := hjmax m (mem_range.mpr (by omega))
    linarith
  cases m with
  | zero => omega
  | succ n =>
    refine ⟨n, by omega, fun i hi => ?_⟩
    exact hmmax i (mem_range.mpr (by have := mem_range.mp hm; omega))

private lemma geometric_prefix (n : ℕ) :
    ∑ i ∈ range n, (15 / 8 : ℝ) ^ i ≤ (5 / 8) * (15 / 8 : ℝ) ^ (n + 1) := by
  have hg := geom_sum_mul (15 / 8 : ℝ) n
  have hp : (0 : ℝ) < (15 / 8 : ℝ) ^ n := by positivity
  rw [pow_succ]
  norm_num at hg
  nlinarith

private lemma log_prefix_le (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ (a i : ℝ)) (n : ℕ)
    (hr : ∀ i ≤ n, Real.log (a i) / (15 / 8 : ℝ) ^ i ≤
      Real.log (a (n + 1)) / (15 / 8 : ℝ) ^ (n + 1)) :
    ∑ i ∈ range n, Real.log (a i) ≤ (5 / 8 : ℝ) * Real.log (a (n + 1)) := by
  have hp : (0 : ℝ) < (15 / 8 : ℝ) ^ (n + 1) := by positivity
  have hl : 0 ≤ Real.log (a (n + 1)) := Real.log_nonneg (ha _)
  calc
    ∑ i ∈ range n, Real.log (a i) ≤
        ∑ i ∈ range n, (Real.log (a (n + 1)) / (15 / 8 : ℝ) ^ (n + 1)) * (15 / 8 : ℝ) ^ i := by
      apply sum_le_sum
      intro i hi
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (15 / 8 : ℝ) ^ i)).mp
        (hr i (by have := mem_range.mp hi; omega))
    _ = (Real.log (a (n + 1)) / (15 / 8 : ℝ) ^ (n + 1)) *
        ∑ i ∈ range n, (15 / 8 : ℝ) ^ i := by rw [mul_sum]
    _ ≤ (Real.log (a (n + 1)) / (15 / 8 : ℝ) ^ (n + 1)) *
        ((5 / 8) * (15 / 8 : ℝ) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (geometric_prefix n) (div_nonneg hl hp.le)
    _ = (5 / 8 : ℝ) * Real.log (a (n + 1)) := by field_simp

private lemma root_lower (a : ℕ → ℤ)
    (ha : ∀ (n : ℕ), ((n : ℝ) + 1) ^ 16 ≤ (a n : ℝ)) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 ≤ (a n : ℝ) ^ (1 / 8 : ℝ) := by
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 16)
    (ha n) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have he : (((n : ℝ) + 1) ^ 16) ^ (1 / 8 : ℝ) = ((n : ℝ) + 1) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [he] at h

private lemma positive_lower (a : ℕ → ℤ)
    (ha : ∀ (n : ℕ), ((n : ℝ) + 1) ^ 16 ≤ (a n : ℝ)) (n : ℕ) :
    1 ≤ (a n : ℝ) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  exact (one_le_pow₀ hn).trans (ha n)

private lemma reciprocal_bound (a : ℕ → ℤ) (hm : StrictMono a)
    (ha : ∀ (n : ℕ), ((n : ℝ) + 1) ^ 16 ≤ (a n : ℝ)) (n k : ℕ) :
    1 / ((a (k + n) : ℝ) * (a (k + n + 1) : ℝ)) ≤
      (1 / (((a n : ℝ) * (a (n + 1) : ℝ)) ^ (7 / 8 : ℝ))) *
        (1 / (((k : ℝ) + 1) ^ 2)) := by
  have hp : ∀ i, 0 < (a i : ℝ) := fun i => lt_of_lt_of_le zero_lt_one (positive_lower a ha i)
  have hmon : (a n : ℝ) * (a (n + 1) : ℝ) ≤
      (a (k + n) : ℝ) * (a (k + n + 1) : ℝ) := by
    apply mul_le_mul
    · exact_mod_cast hm.monotone (Nat.le_add_left n k)
    · exact_mod_cast hm.monotone (by omega : n + 1 ≤ k + n + 1)
    · exact (hp _).le
    · exact (hp _).le
  have hi : (a (k + n) : ℝ) ≤ (a (k + n) : ℝ) * (a (k + n + 1) : ℝ) := by
    nlinarith [positive_lower a ha (k + n + 1), hp (k + n)]
  have hb : ((k : ℝ) + 1) ^ 2 ≤
      ((a (k + n) : ℝ) * (a (k + n + 1) : ℝ)) ^ (1 / 8 : ℝ) := by
    calc
      ((k : ℝ) + 1) ^ 2 ≤ (((k + n : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
          (Nat.cast_nonneg (α := ℝ) n), sq_nonneg (n : ℝ)]
      _ ≤ (a (k + n) : ℝ) ^ (1 / 8 : ℝ) := root_lower a ha _
      _ ≤ _ := Real.rpow_le_rpow (hp _).le hi (by norm_num)
  have hpow := Real.rpow_le_rpow (mul_pos (hp n) (hp (n + 1))).le hmon
    (by norm_num : (0 : ℝ) ≤ 7 / 8)
  have he :
      (((a (k + n) : ℝ) * (a (k + n + 1) : ℝ)) ^ (7 / 8 : ℝ)) *
        (((a (k + n) : ℝ) * (a (k + n + 1) : ℝ)) ^ (1 / 8 : ℝ)) =
          (a (k + n) : ℝ) * (a (k + n + 1) : ℝ) := by
    rw [← Real.rpow_add (mul_pos (hp _) (hp _))]
    norm_num
  have hxn : 0 < (a n : ℝ) * (a (n + 1) : ℝ) := mul_pos (hp _) (hp _)
  have hxi : 0 < (a (k + n) : ℝ) * (a (k + n + 1) : ℝ) := mul_pos (hp _) (hp _)
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul hpow hb (by positivity) (by positivity)).trans_eq he

private lemma weight_summable : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2)) := by
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))

private lemma pair_summable (a : ℕ → ℤ) (hm : StrictMono a)
    (ha : ∀ (n : ℕ), ((n : ℝ) + 1) ^ 16 ≤ (a n : ℝ)) :
    Summable (fun n => 1 / ((a n : ℝ) * (a (n + 1) : ℝ))) := by
  apply Summable.of_nonneg_of_le
    (fun n => (one_div_pos.mpr (mul_pos
      (lt_of_lt_of_le zero_lt_one (positive_lower a ha n))
      (lt_of_lt_of_le zero_lt_one (positive_lower a ha (n + 1))))).le)
    (fun n => by simpa using reciprocal_bound a hm ha 0 n)
    (weight_summable.mul_left _)

private lemma tail_bound (a : ℕ → ℤ) (hm : StrictMono a)
    (ha : ∀ (n : ℕ), ((n : ℝ) + 1) ^ 16 ≤ (a n : ℝ)) (n : ℕ) :
    ∑' k : ℕ, 1 / ((a (k + n) : ℝ) * (a (k + n + 1) : ℝ)) ≤
      (∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2)) /
        (((a n : ℝ) * (a (n + 1) : ℝ)) ^ (7 / 8 : ℝ)) := by
  have h := (pair_summable a hm ha).comp_injective (add_left_injective n)
  have ht := h.tsum_le_tsum (fun k => reciprocal_bound a hm ha n k)
    (weight_summable.mul_left _)
  rw [tsum_mul_left] at ht
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using ht

private lemma record_coefficient (a : ℕ → ℤ) (hm : StrictMono a)
    (ha : ∀ i, 1 ≤ (a i : ℝ)) (n : ℕ)
    (hr : ∀ i ≤ n, Real.log (a i) / (15 / 8 : ℝ) ^ i ≤
      Real.log (a (n + 1)) / (15 / 8 : ℝ) ^ (n + 1)) :
    (∏ i ∈ range (n + 1), (a i : ℝ)) /
        (((a n : ℝ) * (a (n + 1) : ℝ)) ^ (7 / 8 : ℝ)) ≤
      1 / ((a (n + 1) : ℝ) ^ (1 / 8 : ℝ)) := by
  have hp : ∀ i, 0 < (a i : ℝ) := fun i => lt_of_lt_of_le zero_lt_one (ha i)
  have hD : 0 < ∏ i ∈ range (n + 1), (a i : ℝ) := prod_pos (fun i _ => hp i)
  have hX : 0 < (a n : ℝ) * (a (n + 1) : ℝ) := mul_pos (hp _) (hp _)
  apply (Real.log_le_log_iff (div_pos hD (Real.rpow_pos_of_pos hX _))
    (one_div_pos.mpr (Real.rpow_pos_of_pos (hp _) _))).mp
  rw [Real.log_div hD.ne' (Real.rpow_pos_of_pos hX _).ne', Real.log_prod
    (fun i _ => (hp i).ne'), sum_range_succ, Real.log_rpow hX,
    Real.log_mul (hp n).ne' (hp (n + 1)).ne',
    Real.log_div one_ne_zero (Real.rpow_pos_of_pos (hp _) _).ne',
    Real.log_one, Real.log_rpow (hp _)]
  have hl := log_prefix_le a ha n hr
  have hln : Real.log (a n) ≤ Real.log (a (n + 1)) :=
    Real.log_le_log (hp _) (by exact_mod_cast hm.monotone (Nat.le_succ n))
  linarith

private lemma record_tail_bound (a : ℕ → ℤ) (hm : StrictMono a)
    (ha : ∀ (n : ℕ), ((n : ℝ) + 1) ^ 16 ≤ (a n : ℝ)) (n : ℕ)
    (hr : ∀ i ≤ n, Real.log (a i) / (15 / 8 : ℝ) ^ i ≤
      Real.log (a (n + 1)) / (15 / 8 : ℝ) ^ (n + 1)) :
    (∏ i ∈ range (n + 1), (a i : ℝ)) *
        (∑' k : ℕ, 1 / ((a (k + n) : ℝ) * (a (k + n + 1) : ℝ))) ≤
      (∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2)) /
        (((n : ℝ) + 2) ^ 2) := by
  let C : ℝ := ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2)
  have hC : 0 ≤ C := tsum_nonneg (fun k => by positivity)
  have hD : 0 ≤ ∏ i ∈ range (n + 1), (a i : ℝ) :=
    prod_nonneg (fun i _ => (positive_lower a ha i).trans' (by norm_num))
  calc
    _ ≤ (∏ i ∈ range (n + 1), (a i : ℝ)) *
        (C / (((a n : ℝ) * (a (n + 1) : ℝ)) ^ (7 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_left (tail_bound a hm ha n) hD
    _ = C * ((∏ i ∈ range (n + 1), (a i : ℝ)) /
        (((a n : ℝ) * (a (n + 1) : ℝ)) ^ (7 / 8 : ℝ))) := by ring
    _ ≤ C * (1 / ((a (n + 1) : ℝ) ^ (1 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_left (record_coefficient a hm (positive_lower a ha) n hr) hC
    _ = C / ((a (n + 1) : ℝ) ^ (1 / 8 : ℝ)) := by ring
    _ ≤ C / (((n : ℝ) + 2) ^ 2) := by
      apply div_le_div_of_nonneg_left hC (by positivity)
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        root_lower a ha (n + 1)

private lemma partial_integral (a : ℕ → ℤ) (hp : ∀ i, 0 < (a i : ℝ)) (n : ℕ) :
    ∃ z : ℤ, (∏ i ∈ range (n + 1), (a i : ℝ)) *
      (∑ k ∈ range n, 1 / ((a k : ℝ) * (a (k + 1) : ℝ))) = (z : ℝ) := by
  have hd : ∀ k ∈ range n, a k * a (k + 1) ∣ ∏ i ∈ range (n + 1), a i := by
    intro k hk
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ range (n + 1) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp only [mem_range] at hk ⊢ <;> omega
    have h := prod_dvd_prod_of_subset {k, k + 1} (range (n + 1)) a hsub
    simpa only [prod_pair (by omega : k ≠ k + 1)] using h
  refine ⟨∑ k ∈ range n, (∏ i ∈ range (n + 1), a i) / (a k * a (k + 1)), ?_⟩
  rw [Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [Int.cast_div (hd k hk) (by push_cast; exact (mul_pos (hp _) (hp _)).ne')]
  push_cast
  ring

private lemma positive_irrational (a : ℕ → ℤ) (hm : StrictMono a)
    (ha : ∀ (n : ℕ), ((n : ℝ) + 1) ^ 16 ≤ (a n : ℝ))
    (hμ : Tendsto (fun n => Real.log (a n) / (15 / 8 : ℝ) ^ n) atTop atTop) :
    Irrational (∑' k : ℕ, 1 / ((a k : ℝ) * (a (k + 1) : ℝ))) := by
  have hp : ∀ i, 0 < (a i : ℝ) := fun i => lt_of_lt_of_le zero_lt_one (positive_lower a ha i)
  have hs := pair_summable a hm ha
  by_contra hirr
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hirr
  let C : ℝ := ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2)
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((r.den : ℝ) * C)
  obtain ⟨n, hn, hrec⟩ := record_index _ hμ N
  let D : ℤ := ∏ i ∈ range (n + 1), a i
  let R : ℝ := ∑' k : ℕ, 1 / ((a (k + n) : ℝ) * (a (k + n + 1) : ℝ))
  have hD : (D : ℝ) = ∏ i ∈ range (n + 1), (a i : ℝ) := by simp only [D, Int.cast_prod]
  have hDp : 0 < (D : ℝ) := by rw [hD]; exact prod_pos (fun i _ => hp i)
  have hR : 0 < R := (hs.comp_injective (add_left_injective n)).tsum_pos
    (fun k => (one_div_pos.mpr (mul_pos (hp _) (hp _))).le) 0
    (one_div_pos.mpr (mul_pos (hp _) (hp _)))
  obtain ⟨z, hz⟩ := partial_integral a hp n
  have hsmall : (r.den : ℝ) * (D : ℝ) * R < 1 := by
    have hb := mul_le_mul_of_nonneg_left (record_tail_bound a hm ha n hrec) hq.le
    rw [← hD] at hb
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hnum : (r.den : ℝ) * C < ((n : ℝ) + 2) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    have ht := (div_lt_one (by positivity : (0 : ℝ) < ((n : ℝ) + 2) ^ 2)).mpr hnum
    calc
      _ ≤ (r.den : ℝ) * (C / (((n : ℝ) + 2) ^ 2)) := by simpa only [mul_assoc] using hb
      _ = (r.den : ℝ) * C / (((n : ℝ) + 2) ^ 2) := by ring
      _ < 1 := ht
  have hsum : R = (r : ℝ) - ∑ k ∈ range n, 1 / ((a k : ℝ) * (a (k + 1) : ℝ)) := by
    have h := hs.sum_add_tsum_nat_add n
    rw [hr] at h
    dsimp [R]
    linarith
  have hrat : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by exact_mod_cast r.den_mul_eq_num
  have hz' : (D : ℝ) * (∑ k ∈ range n, 1 / ((a k : ℝ) * (a (k + 1) : ℝ))) = (z : ℝ) := by
    rw [hD]
    exact hz
  have hint : (r.den : ℝ) * (D : ℝ) * R = ((D * r.num - (r.den : ℤ) * z : ℤ) : ℝ) := by
    calc
      _ = (D : ℝ) * ((r.den : ℝ) * (r : ℝ)) -
          (r.den : ℝ) * ((D : ℝ) * (∑ k ∈ range n,
            1 / ((a k : ℝ) * (a (k + 1) : ℝ)))) := by rw [hsum]; ring
      _ = _ := by rw [hrat, hz']; push_cast; ring
  have hpos : 0 < D * r.num - (r.den : ℤ) * z := by
    have h : 0 < (r.den : ℝ) * (D : ℝ) * R := mul_pos (mul_pos hq hDp) hR
    rw [hint] at h
    exact_mod_cast h
  have hone : (1 : ℝ) ≤ ((D * r.num - (r.den : ℤ) * z : ℤ) : ℝ) := by
    exact_mod_cast (Int.add_one_le_iff.mpr hpos : 0 + 1 ≤ D * r.num - (r.den : ℤ) * z)
  rw [← hint] at hone
  linarith

/-- **The main irrationality statement of Erdős Problem 1051, as a statement.** Erdős Problem 1051
asks
whether $\sum_{n=1}^{\infty}\frac{1}{a_na_{n+1}}$ is irrational for every sequence of integers
$1\leq a_1\lt a_2\lt \cdots$ with $\liminf a_n^{1/2^n}>1$. It is posed in Erdős Problems, Problem
1051
(erdosproblems.com/1051).

Sources:
- K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging series: a problem of Erdős and Graham, arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442, published as Bull. London Math. Soc. 58 (2026), e70457, doi:10.1112/blms.70457; T. Feng et al., Semi-Autonomous Mathematics Discovery with Gemini: a case study on the Erdős problems, arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401; Erdős Problems #1051, https://www.erdosproblems.com/1051.
-/
public theorem mainIrrationality_holds : mainIrrationality := by
  intro a hm hg
  change Irrational (∑' k : ℕ, 1 / ((a k : ℝ) * (a (k + 1) : ℝ)))
  obtain ⟨δ, hδ, hg⟩ := growth_log a hm hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (polynomial_lower a δ hδ hg)
  let b : ℕ → ℤ := fun n => a (n + N)
  have hmb : StrictMono b := fun i j hij => hm (Nat.add_lt_add_right hij N)
  have hb : ∀ (n : ℕ), ((n : ℝ) + 1) ^ 16 ≤ (b n : ℝ) := by
    intro n
    apply le_trans _ (hN (n + N) (Nat.le_add_left N n))
    apply pow_le_pow_left₀ (by positivity) _ 16
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hgb : ∀ᶠ n in atTop, δ * 2 ^ n ≤ Real.log (b n) := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually hg] with n hn
    apply le_trans _ hn.2
    rw [pow_add, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hirr := positive_irrational b hmb hb (normalized_log_tendsto b δ hδ hgb)
  have hs : Summable (fun n => 1 / ((a n : ℝ) * (a (n + 1) : ℝ))) := by
    apply (summable_nat_add_iff N).mp
    simpa only [b, Nat.add_assoc, Nat.add_comm 1 N] using pair_summable b hmb hb
  let q : ℚ := ∑ k ∈ range N, 1 / ((a k : ℚ) * (a (k + 1) : ℚ))
  have hq : (q : ℝ) = ∑ k ∈ range N, 1 / ((a k : ℝ) * (a (k + 1) : ℝ)) := by
    dsimp [q]
    push_cast
    rfl
  have hi := hirr.ratCast_add q
  rw [hq] at hi
  have ht := hs.sum_add_tsum_nat_add N
  have he : (∑' k : ℕ, 1 / ((b k : ℝ) * (b (k + 1) : ℝ))) =
      ∑' k : ℕ, 1 / ((a (k + N) : ℝ) * (a (k + N + 1) : ℝ)) := by
    simp only [b, Nat.add_assoc, Nat.add_comm 1 N]
  rwa [he, ht] at hi

end MathlibExt.NumberTheory.ErdosProblem1051Wanted
