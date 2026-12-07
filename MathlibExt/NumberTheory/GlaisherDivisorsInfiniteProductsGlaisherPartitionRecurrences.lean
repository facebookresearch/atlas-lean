/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.NumberTheory.GlaisherOverpartitionDivisors
import MathlibExt.RingTheory.PowerSeries.SeriesDivisorCalculus
import MathlibExt.RingTheory.PowerSeries.SeriesDivisorPowRecursion

/-!
# Recurrences for even and distinct partitions and overpartitions

The partition generating products give recurrences with divisor sums. The even-part,
distinct-part and overpartition recurrences are expressed in terms of the sum of divisors.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 10.
-/

open Finset Filter PowerSeries
open scoped ArithmeticFunction.sigma PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

/-- `σ(m)` as an integer. -/
local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)
/-- `σ(m / k)`, which is `0` unless `k ∣ m`. -/
local notation "σdiv" k:max m:max => (if k ∣ m then ((σ 1 (m / k) : ℕ) : ℤ) else 0)
/-- `d_B(m)`: sum of the odd divisors of `m`. -/
local notation "dB" m:max => ∑ d ∈ Nat.divisors m with Odd d, (d : ℤ)
/-- `d_C(m)`: sum of the even divisors of `m`. -/
local notation "dC" m:max => ∑ d ∈ Nat.divisors m with Even d, (d : ℤ)
/-- `d_D(m)`: sum of the divisors `d` of `m` with `m / d` odd. -/
local notation "dD" m:max => ∑ d ∈ Nat.divisors m with Odd (m / d), (d : ℤ)
/-- `d_G(m) = ∑_{d ∣ m} (-1)^(m/d-1) d`. -/
local notation "dG" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (m / d - 1) * (d : ℤ)
/-- `p_o(m)`, the number of partitions of `m` into odd parts. -/
local notation "po" m:max => ((Finset.card (Nat.Partition.odds m) : ℕ) : ℤ)
/-- `p_d(m)`, the number of partitions of `m` into distinct parts. -/
local notation "pd" m:max => ((Finset.card (Nat.Partition.distincts m) : ℕ) : ℤ)
set_option quotPrecheck false in
/-- `p_e(m)`, the number of partitions of `m` into even parts. -/
local notation "pe" m:max =>
  ((Finset.card (Finset.filter (fun π : Nat.Partition m => ∀ i ∈ π.parts, Even i)
    Finset.univ) : ℕ) : ℤ)
/-- `p̄(m)`, the number of overpartitions of `m`. -/
local notation "pbar" m:max => ((Nat.card (Nat.Overpartition m) : ℕ) : ℤ)

private lemma recurrence_of_hasProd (A : ℕ → ℤ⟦X⟧) (s : ℕ → ℕ → ℤ)
    (F : ℤ⟦X⟧) (hF : HasProd A F)
    (hA : ∀ (j n : ℕ), (n : ℤ) * coeff n (A j) =
      ∑ i ∈ Icc 1 n, s j i * coeff (n - i) (A j))
    (hs : ∀ j i, 0 < i → i ≤ j → s j i = 0) (n : ℕ) :
    (n : ℤ) * coeff n F =
      ∑ i ∈ Icc 1 n, (∑ j ∈ range n, s j i) * coeff (n - i) F := by
  have hp (t : Finset ℕ) (k : ℕ) :
      (k : ℤ) * coeff k (∏ j ∈ t, A j) =
        ∑ i ∈ Icc 1 k, (∑ j ∈ t, s j i) * coeff (k - i) (∏ j ∈ t, A j) := by
    induction t using Finset.induction_on generalizing k with
    | empty => cases k <;> simp [coeff_one]
    | @insert j t hj ih =>
      simpa only [prod_insert hj, sum_insert hj] using
        series_divisor_add_of_mul _ _ (s j) (fun i ↦ ∑ j ∈ t, s j i) (hA j) ih k
  have hev (k : ℕ) : ∀ᶠ t : Finset ℕ in atTop,
      coeff k (∏ j ∈ t, A j) = coeff k F := by
    have h := (WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mp hF k
    exact h.eventually (show ∀ᶠ z : ℤ in nhds (coeff k F), z = coeff k F from
      by simp [nhds_discrete])
  obtain ⟨t, ht, hc⟩ := ((eventually_ge_atTop (range n)).and
    ((eventually_all_finset (range (n + 1))).mpr fun k _ ↦ hev k)).exists
  rw [← hc n (mem_range.mpr (Nat.lt_succ_self n)), hp]
  refine sum_congr rfl fun i hi ↦ ?_
  have hsum : (∑ j ∈ t, s j i) = ∑ j ∈ range n, s j i := by
    symm
    apply sum_subset ht
    intro j hj hjn
    exact hs j i (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (by simpa using hjn))
  rw [hsum, hc (n - i) (mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..)))]

private lemma geometric_recurrence (n : ℕ) :
    (n : ℤ) * coeff n (PowerSeries.mk fun _ ↦ (1 : ℤ)) =
      ∑ i ∈ Icc 1 n, (1 : ℤ) * coeff (n - i) (PowerSeries.mk fun _ ↦ (1 : ℤ)) := by
  simp [coeff_mk, sum_const, Nat.card_Icc]

private lemma distinct_factor_recurrence (n : ℕ) :
    (n : ℤ) * coeff n (1 + X : ℤ⟦X⟧) =
      ∑ i ∈ Icc 1 n, (-1 : ℤ) ^ (i - 1) * coeff (n - i) (1 + X : ℤ⟦X⟧) := by
  have h := (series_divisor_calculus _ _
    ((series_divisor_calculus _ _ geometric_recurrence).1 (1 - X)
      (PowerSeries.mk_one_mul_one_sub_eq_one ℤ))).2.1 n
  have hr : rescale (-1 : ℤ) (1 - X) = (1 + X : ℤ⟦X⟧) := by
    simp [rescale_X]
  rw [hr] at h
  refine h.trans (sum_congr rfl fun i hi ↦ ?_)
  have hi1 := (mem_Icc.mp hi).1
  rw [← pow_succ, show i + 1 = (i - 1) + 2 by omega, pow_add]
  norm_num

private lemma expand_constant_tail (d : ℕ) (hd : d ≠ 0) (a : ℤ) :
    expand d hd (PowerSeries.mk fun k ↦ if k = 0 then 1 else a) =
      1 + ∑' j : ℕ, a • (X : ℤ⟦X⟧) ^ (d * (j + 1)) := by
  ext k
  have hsum : Summable (fun j : ℕ ↦ a • (X : ℤ⟦X⟧) ^ (d * (j + 1))) :=
    Nat.Partition.summable_genFun_term' (fun _ _ ↦ a) hd
  rw [coeff_expand, map_add, hsum.map_tsum _ (WithPiTopology.continuous_coeff ℤ k)]
  simp only [coeff_mk, coeff_one]
  by_cases hk : k = 0
  · subst k
    simp [hd]
  by_cases hdk : d ∣ k
  · obtain ⟨t, rfl⟩ := hdk
    have ht : t ≠ 0 := by intro ht; simp [ht] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [ite_eq_left (dvd_mul_right d (j + 1)), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      ite_eq_right (Nat.succ_ne_zero j), ite_eq_right hk, zero_add, tsum_eq_single j]
    · simp
    · intro b hb
      have hne : d * (j + 1) ≠ d * (b + 1) := fun h ↦
        hb (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h)).symm
      simp [hne]
  · rw [ite_eq_right hdk, ite_eq_right hk, zero_add]
    symm
    calc
      _ = ∑' j : ℕ, (0 : ℤ) := by
        apply tsum_congr
        intro j
        have hne : k ≠ d * (j + 1) := fun h ↦ hdk (h ▸ dvd_mul_right d (j + 1))
        simp [hne]
      _ = 0 := tsum_zero

private lemma overpartition_factor_recurrence (n : ℕ) :
    (n : ℤ) * coeff n (PowerSeries.mk fun k ↦ if k = 0 then 1 else (2 : ℤ)) =
      ∑ i ∈ Icc 1 n, (1 + (-1 : ℤ) ^ (i - 1)) *
        coeff (n - i) (PowerSeries.mk fun k ↦ if k = 0 then 1 else (2 : ℤ)) := by
  have heq : (1 + X : ℤ⟦X⟧) * (PowerSeries.mk fun _ ↦ (1 : ℤ)) =
      PowerSeries.mk fun k ↦ if k = 0 then 1 else (2 : ℤ) := by
    ext k
    rw [add_mul, one_mul, map_add]
    cases k <;> simp [coeff_succ_X_mul]
  simpa only [heq, add_comm] using series_divisor_add_of_mul _ _ _ _
    distinct_factor_recurrence geometric_recurrence n

private lemma sum_shifted_divisors (n i : ℕ) (hi : i ∈ Icc 1 n) (f : ℕ → ℤ) :
    (∑ j ∈ range n, if j + 1 ∣ i then f (j + 1) else 0) = ∑ d ∈ i.divisors, f d := by
  rw [← sum_filter]
  refine sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hj).2,
      Nat.ne_zero_of_lt (mem_Icc.mp hi).1⟩
  · intro a _ b _ hab
    omega
  · intro d hd
    have hd1 := Nat.pos_of_mem_divisors hd
    have hdn := (Nat.divisor_le hd).trans (mem_Icc.mp hi).2
    refine ⟨d - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    simpa [Nat.sub_add_cancel hd1] using Nat.dvd_of_mem_divisors hd

private lemma restricted_recurrence (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (n : ℤ) * ((Nat.Partition.restricted n p).card : ℤ) =
      ∑ i ∈ Icc 1 n, (∑ d ∈ i.divisors with p d, (d : ℤ)) *
        ((Nat.Partition.restricted (n - i) p).card : ℤ) := by
  let A (j : ℕ) : ℤ⟦X⟧ := if p (j + 1) then
    expand (j + 1) (Nat.succ_ne_zero j) (PowerSeries.mk fun _ ↦ (1 : ℤ)) else 1
  let s (j i : ℕ) : ℤ := if p (j + 1) ∧ j + 1 ∣ i then (j + 1 : ℕ) else 0
  have hprod : HasProd A (PowerSeries.mk fun k ↦ ((Nat.Partition.restricted k p).card : ℤ)) := by
    convert Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ p using 1
    funext j
    dsimp [A]
    split_ifs
    · have htail := expand_constant_tail (j + 1) (Nat.succ_ne_zero j) 1
      simp only [ite_self] at htail
      rw [htail]
      symm
      rw [tsum_eq_zero_add' (by
        simpa [pow_mul] using ((summable_nat_add_iff 1).mpr
          (WithPiTopology.summable_pow_of_constantCoeff_eq_zero
            (f := (X : ℤ⟦X⟧) ^ (j + 1)) (by simp))))]
      simp
    · rfl
  have hfactor (j k : ℕ) : (k : ℤ) * coeff k (A j) =
      ∑ i ∈ Icc 1 k, s j i * coeff (k - i) (A j) := by
    by_cases hj : p (j + 1)
    · simpa [A, s, hj] using (series_divisor_calculus _ _ geometric_recurrence).2.2.1
        (j + 1) (Nat.succ_ne_zero j) k
    · cases k <;> simp [A, s, hj, coeff_one]
  have hs (j i : ℕ) (hip : 0 < i) (hi : i ≤ j) : s j i = 0 := by
    simp only [s]
    split_ifs with h
    · have := Nat.le_of_dvd hip h.2
      omega
    · rfl
  have h := recurrence_of_hasProd A s _ hprod hfactor hs n
  simp only [coeff_mk] at h
  refine h.trans (sum_congr rfl fun i hi ↦ ?_)
  congr 1
  simpa only [s, ← ite_and, and_comm, sum_filter] using
    sum_shifted_divisors n i hi (fun d ↦ if p d then (d : ℤ) else 0)

private lemma distinct_recurrence (n : ℕ) :
    (n : ℤ) * pd n = ∑ i ∈ Icc 1 n, (dG i) * pd (n - i) := by
  let A (j : ℕ) : ℤ⟦X⟧ := expand (j + 1) (Nat.succ_ne_zero j) (1 + X)
  let s (j i : ℕ) : ℤ := if j + 1 ∣ i then
    (j + 1 : ℕ) * (-1 : ℤ) ^ (i / (j + 1) - 1) else 0
  have hprod : HasProd A (PowerSeries.mk fun k ↦ pd k) := by
    simpa [A, map_add, expand_X, Nat.Partition.countRestricted_two, sum_range_succ] using
      Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (by decide : 0 < 2)
  have hf (j k : ℕ) : (k : ℤ) * coeff k (A j) =
      ∑ i ∈ Icc 1 k, s j i * coeff (k - i) (A j) := by
    exact (series_divisor_calculus _ _ distinct_factor_recurrence).2.2.1
      (j + 1) (Nat.succ_ne_zero j) k
  have hs (j i : ℕ) (hip : 0 < i) (hi : i ≤ j) : s j i = 0 := by
    dsimp [s]
    split_ifs with h
    · have := Nat.le_of_dvd hip h
      omega
    · rfl
  have h := recurrence_of_hasProd A s _ hprod hf hs n
  simp only [coeff_mk] at h
  refine h.trans (sum_congr rfl fun i hi ↦ ?_)
  rw [show (∑ j ∈ range n, s j i) = dG i from
    (sum_shifted_divisors n i hi (fun d ↦ (d : ℤ) * (-1 : ℤ) ^ (i / d - 1))).trans
      (sum_congr rfl fun _ _ ↦ mul_comm ..)]

private lemma overpartition_recurrence (n : ℕ) :
    (n : ℤ) * pbar n =
      ∑ i ∈ Icc 1 n, ((σ₁ i) + dG i) * pbar (n - i) := by
  let A (j : ℕ) : ℤ⟦X⟧ := expand (j + 1) (Nat.succ_ne_zero j)
    (PowerSeries.mk fun k ↦ if k = 0 then 1 else (2 : ℤ))
  let s (j i : ℕ) : ℤ := if j + 1 ∣ i then
    (j + 1 : ℕ) * (1 + (-1 : ℤ) ^ (i / (j + 1) - 1)) else 0
  have hprod : HasProd A (Nat.Partition.genFun (fun _ _ ↦ (2 : ℤ))) := by
    convert Nat.Partition.hasProd_genFun (fun _ _ ↦ (2 : ℤ)) using 1
    funext j
    exact expand_constant_tail (j + 1) (Nat.succ_ne_zero j) 2
  have hf (j k : ℕ) : (k : ℤ) * coeff k (A j) =
      ∑ i ∈ Icc 1 k, s j i * coeff (k - i) (A j) := by
    exact (series_divisor_calculus _ _ overpartition_factor_recurrence).2.2.1
      (j + 1) (Nat.succ_ne_zero j) k
  have hs (j i : ℕ) (hip : 0 < i) (hi : i ≤ j) : s j i = 0 := by
    dsimp [s]
    split_ifs with h
    · have := Nat.le_of_dvd hip h
      omega
    · rfl
  have h := recurrence_of_hasProd A s _ hprod hf hs n
  rw [← overpartition_card_eq_coeff_genFun] at h
  refine h.trans (sum_congr rfl fun i hi ↦ ?_)
  rw [← overpartition_card_eq_coeff_genFun]
  congr 1
  rw [show (∑ j ∈ range n, s j i) =
      ∑ d ∈ i.divisors, (d : ℤ) * (1 + (-1 : ℤ) ^ (i / d - 1)) from
    sum_shifted_divisors n i hi (fun d ↦ (d : ℤ) * (1 + (-1 : ℤ) ^ (i / d - 1)))]
  simp_rw [mul_add, mul_one, mul_comm (↑_ : ℤ)]
  rw [sum_add_distrib, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]

private lemma alternating_divisor_sigma (n : ℕ) :
    dG n = (σ₁ n) - 2 * σdiv 2 n := by
  have h : (dG n) + σ₁ n = 2 * dD n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, ← sum_add_distrib, mul_sum,
      sum_filter]
    refine sum_congr rfl fun d hd ↦ ?_
    have hp : 1 ≤ n / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    rcases Nat.even_or_odd (n / d - 1) with he | ho
    · have hodd : Odd (n / d) := by
        simpa [Nat.sub_add_cancel hp] using he.add_odd (by decide : Odd 1)
      rw [he.neg_one_pow, ite_eq_left hodd]
      ring
    · have heven : Even (n / d) := by
        simpa [Nat.sub_add_cancel hp] using ho.add_odd (by decide : Odd 1)
      rw [ho.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
      ring
  rw [(overpartition_glaisher_dD_formulas n).1.1] at h
  calc
    dG n = ((dG n) + σ₁ n) - σ₁ n := (add_sub_cancel_right ..).symm
    _ = (σ₁ n) - 2 * σdiv 2 n := by rw [h]; ring

private lemma even_divisor_sigma (n : ℕ) : dC n = 2 * σdiv 2 n := by
  by_cases hn : n = 0
  · subst n
    simp
  by_cases h2 : 2 ∣ n
  · rw [ite_eq_left h2, ArithmeticFunction.sigma_one_apply, Nat.cast_sum, mul_sum]
    symm
    refine sum_bij (fun d _ ↦ 2 * d) ?_ ?_ ?_ (fun _ _ ↦ by simp)
    · intro d hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd h2).mp (Nat.dvd_of_mem_divisors hd), hn⟩,
        (by decide : Even (2 : ℕ)).mul_right d⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hab
    · intro d hd
      obtain ⟨hd, he⟩ := mem_filter.mp hd
      obtain ⟨t, rfl⟩ := he.two_dvd
      refine ⟨t, Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h2).mpr
        (Nat.dvd_of_mem_divisors hd), ?_⟩, rfl⟩
      exact Nat.ne_zero_of_lt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h2)
        (by decide : 0 < 2))
  · rw [ite_eq_right h2, mul_zero]
    refine sum_eq_zero fun d hd ↦ ?_
    obtain ⟨hd, he⟩ := mem_filter.mp hd
    exact (h2 (he.two_dvd.trans (Nat.dvd_of_mem_divisors hd))).elim

/-- **Recurrences for partitions into even or distinct parts and for overpartitions.** Let $n$
be a natural number. Let $p_e(m)$, $p_o(m)$ and $p_d(m)$ be the numbers of partitions of $m$
into even parts, into odd parts and into distinct parts, and let $\bar p(m)$ be the number of
overpartitions of $m$. For a positive integer $m$, write $\sigma(m)$ for the sum of the divisors
of $m$, $\sigma(m/2)$ for $\sigma$ evaluated at $m/2$ when $m$ is even and for $0$ when $m$ is
odd, $d_B(m)$ and $d_C(m)$ for the sums of the odd and of the even divisors of $m$, $d_D(m)$ for
the sum of the divisors $d$ of $m$ with $m/d$ odd, and $d_G(m) = \sum_{d \mid m} (-1)^{m/d-1} d$.
Then, with every sum running over $1 \le i \le n$,
$n\,p_e(n) = \sum_i d_C(i)\,p_e(n-i) = 2\sum_i \sigma(i/2)\,p_e(n-i)$,
$n\,p_d(n) = \sum_i d_B(i)\,p_o(n-i) = \sum_i d_G(i)\,p_d(n-i) =
\sum_i (\sigma(i) - 2\sigma(i/2))\,p_d(n-i)$, and
$n\,\bar p(n) = 2\sum_i d_D(i)\,\bar p(n-i) = 2\sum_i (\sigma(i) - \sigma(i/2))\,\bar p(n-i)$.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 10
(`jis-2024-24.1.6-thm-10`). -/
public theorem glaisher_partition_recurrences (n : ℕ) :
    ((n : ℤ) * pe n = ∑ i ∈ Finset.Icc 1 n, (dC i) * pe (n - i) ∧
      ∑ i ∈ Finset.Icc 1 n, (dC i) * pe (n - i) =
        2 * ∑ i ∈ Finset.Icc 1 n, (σdiv 2 i) * pe (n - i)) ∧
    ((n : ℤ) * pd n = ∑ i ∈ Finset.Icc 1 n, (dB i) * po (n - i) ∧
      ∑ i ∈ Finset.Icc 1 n, (dB i) * po (n - i) = ∑ i ∈ Finset.Icc 1 n, (dG i) * pd (n - i) ∧
      ∑ i ∈ Finset.Icc 1 n, (dG i) * pd (n - i) =
        ∑ i ∈ Finset.Icc 1 n, ((σ₁ i) - 2 * σdiv 2 i) * pd (n - i)) ∧
    ((n : ℤ) * pbar n = 2 * ∑ i ∈ Finset.Icc 1 n, (dD i) * pbar (n - i) ∧
      2 * ∑ i ∈ Finset.Icc 1 n, (dD i) * pbar (n - i) =
        2 * ∑ i ∈ Finset.Icc 1 n, ((σ₁ i) - σdiv 2 i) * pbar (n - i)) := by
  have he : (n : ℤ) * pe n = ∑ i ∈ Icc 1 n, (dC i) * pe (n - i) :=
    restricted_recurrence Even n
  have ho : (n : ℤ) * pd n = ∑ i ∈ Icc 1 n, (dB i) * po (n - i) := by
    rw [← Nat.Partition.card_odds_eq_card_distincts]
    simpa only [Nat.Partition.odds, Nat.not_even_iff_odd] using restricted_recurrence Odd n
  have hd := distinct_recurrence n
  have hb : (n : ℤ) * pbar n = 2 * ∑ i ∈ Icc 1 n, (dD i) * pbar (n - i) := by
    rw [overpartition_recurrence, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have h := (overpartition_glaisher_dD_formulas i).1.1
    rw [alternating_divisor_sigma]
    calc
      ((σ₁ i) + ((σ₁ i) - 2 * σdiv 2 i)) * pbar (n - i) =
          (2 * ((σ₁ i) - σdiv 2 i)) * pbar (n - i) := by ring
      _ = 2 * ((dD i) * pbar (n - i)) := by rw [← h]; ring
  refine ⟨⟨he, ?_⟩, ⟨ho, ho.symm.trans hd, ?_⟩, ⟨hb, ?_⟩⟩
  · rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [even_divisor_sigma]; ring
  · exact sum_congr rfl fun i _ ↦ by rw [alternating_divisor_sigma]
  · congr 1
    exact sum_congr rfl fun i _ ↦ by
      rw [mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        (overpartition_glaisher_dD_formulas i).1.1]

end

end MetaMathlibExt
