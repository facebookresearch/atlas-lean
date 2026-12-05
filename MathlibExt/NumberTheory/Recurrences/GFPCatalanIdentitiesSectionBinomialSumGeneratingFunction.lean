/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
import MathlibExt.Data.Nat.Choose.AlternatingShiftedSum

/-! # Generating function of the binomial section sums

`sectionBinomialSum_generatingFunction` states that the generating series of the section sums
`T_{ℓ,s}(n; t) = ∑_i C(n, ℓ i + s) t^i` multiplied by `(1-x)^ℓ - t x^ℓ` is the polynomial of
the initial values, for `s < ℓ`.

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62
(2024), Article florez11012023.
-/

namespace MetaMathlibExt

open Finset

-- The alternating section sum vanishes below the section width.
private theorem alternating_section_zero {ℓ s N : ℕ} (hs : s < ℓ) (hℓN : ℓ ≤ N) :
    ∑ i ∈ range (ℓ + 1), (ℓ.choose i : ℤ) * (-1) ^ i * ((N - i).choose s : ℤ) = 0 := by
  induction ℓ generalizing s N with
  | zero => omega
  | succ ℓ ih =>
    have hterm : ∀ i ∈ range (ℓ + 1),
        ((ℓ + 1).choose (i + 1) : ℤ) * (-1) ^ (i + 1) * ((N - (i + 1)).choose s : ℤ) =
        -((ℓ.choose i : ℤ) * (-1) ^ i * (((N - 1) - i).choose s : ℤ)) +
          -((ℓ.choose (i + 1) : ℤ) * (-1) ^ i * (((N - 1) - i).choose s : ℤ)) := by
      intro i _
      rw [Nat.choose_succ_succ', Nat.cast_add, show N - (i + 1) = (N - 1) - i by omega,
        pow_succ]
      ring
    have hS1 : (∑ i ∈ range (ℓ + 1),
          (ℓ.choose (i + 1) : ℤ) * (-1) ^ i * (((N - 1) - i).choose s : ℤ)) =
        (N.choose s : ℤ) -
          ∑ k ∈ range (ℓ + 1), (ℓ.choose k : ℤ) * (-1) ^ k * ((N - k).choose s : ℤ) := by
      have hneg : ∀ i ∈ range (ℓ + 1),
          (ℓ.choose (i + 1) : ℤ) * (-1) ^ i * (((N - 1) - i).choose s : ℤ) =
          -((ℓ.choose (i + 1) : ℤ) * (-1) ^ (i + 1) * ((N - (i + 1)).choose s : ℤ)) := by
        intro i _
        rw [show N - (i + 1) = (N - 1) - i by omega, pow_succ]
        ring
      have htop : (ℓ.choose (ℓ + 1) : ℤ) * (-1) ^ (ℓ + 1) *
          ((N - (ℓ + 1)).choose s : ℤ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self ℓ)]
        simp
      have h0 : (ℓ.choose 0 : ℤ) * (-1) ^ (0 : ℕ) * ((N - 0).choose s : ℤ) =
          (N.choose s : ℤ) := by
        simp [Nat.choose_zero_right]
      have hpeel : (∑ i ∈ range (ℓ + 1), (ℓ.choose (i + 1) : ℤ) * (-1) ^ (i + 1) *
            ((N - (i + 1)).choose s : ℤ)) +
          ((ℓ.choose 0 : ℤ) * (-1) ^ (0 : ℕ) * ((N - 0).choose s : ℤ)) =
          (∑ k ∈ range (ℓ + 1), (ℓ.choose k : ℤ) * (-1) ^ k * ((N - k).choose s : ℤ)) := by
        rw [← sum_range_succ' (fun k => (ℓ.choose k : ℤ) * (-1) ^ k *
          ((N - k).choose s : ℤ)), sum_range_succ, htop, add_zero]
      rw [h0] at hpeel
      rw [sum_congr rfl hneg, sum_neg_distrib, ← hpeel]
      ring
    have hmain : (∑ i ∈ range (ℓ + 1 + 1), ((ℓ + 1).choose i : ℤ) * (-1) ^ i *
          ((N - i).choose s : ℤ)) =
        (∑ k ∈ range (ℓ + 1), (ℓ.choose k : ℤ) * (-1) ^ k * ((N - k).choose s : ℤ)) -
          ∑ i ∈ range (ℓ + 1), (ℓ.choose i : ℤ) * (-1) ^ i *
            (((N - 1) - i).choose s : ℤ) := by
      have h0' : ((ℓ + 1).choose 0 : ℤ) * (-1) ^ (0 : ℕ) * ((N - 0).choose s : ℤ) =
          (N.choose s : ℤ) := by
        simp [Nat.choose_zero_right]
      rw [sum_range_succ', sum_congr rfl hterm, sum_add_distrib, sum_neg_distrib,
        sum_neg_distrib, hS1, h0']
      ring
    rw [hmain]
    by_cases hsℓ : s < ℓ
    · rw [ih hsℓ (by omega), ih hsℓ (by omega), sub_zero]
    · have hs' : ℓ = s := by omega
      subst hs'
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        simp
      · have hA1 : (∑ i ∈ range (ℓ + 1), (ℓ.choose i : ℤ) * (-1) ^ i *
            (((N - 1) - i).choose ℓ : ℤ)) = 1 := by
          have h := alternating_sum_choose_mul_choose_sub (ℓ := ℓ) (n := N - 1) (j := 1)
            (s := 0) (by omega) (by omega) (by omega) (by omega)
          simpa [Nat.choose_zero_right] using h
        have hB1 : (∑ k ∈ range (ℓ + 1), (ℓ.choose k : ℤ) * (-1) ^ k *
            ((N - k).choose ℓ : ℤ)) = 1 := by
          have h := alternating_sum_choose_mul_choose_sub (ℓ := ℓ) (n := N) (j := 1)
            (s := 0) (by omega) (by omega) (by omega) (by omega)
          simpa [Nat.choose_zero_right] using h
        rw [hB1, hA1, sub_self]

-- The section sums satisfy the recurrence with characteristic series `(1-x)^ℓ - t x^ℓ`.
private theorem sectionBinomialSum_recurrence {R : Type*} [CommRing R] (t : R) {ℓ s : ℕ}
    (hs : s < ℓ) (n : ℕ) :
    (∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i *
        ∑ j ∈ range (n + ℓ - i + 1), ((n + ℓ - i).choose (ℓ * j + s) : R) * t ^ j) -
      t * ∑ j ∈ range (n + 1), (n.choose (ℓ * j + s) : R) * t ^ j = 0 := by
  have hℓ : 1 ≤ ℓ := by omega
  have hjle : ∀ j : ℕ, j ≤ ℓ * j + s := by
    intro j
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le hℓ
    rw [add_mul, one_mul]
    omega
  have hextend : ∀ i ∈ range (ℓ + 1),
      ((ℓ.choose i : R) * (-1) ^ i *
        ∑ j ∈ range (n + ℓ - i + 1), ((n + ℓ - i).choose (ℓ * j + s) : R) * t ^ j) =
        (ℓ.choose i : R) * (-1) ^ i *
        ∑ j ∈ range (n + ℓ + 1), ((n + ℓ - i).choose (ℓ * j + s) : R) * t ^ j := by
    intro i _
    congr 1
    apply sum_subset (range_mono (by omega))
    intro j _ hjn
    simp only [mem_range, not_lt] at hjn
    have h0 : (n + ℓ - i).choose (ℓ * j + s) = 0 :=
      Nat.choose_eq_zero_of_lt (by have h := hjle j; omega)
    rw [h0, Nat.cast_zero, zero_mul]
  have hswap : (∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i *
        ∑ j ∈ range (n + ℓ + 1), ((n + ℓ - i).choose (ℓ * j + s) : R) * t ^ j) =
      ∑ j ∈ range (n + ℓ + 1), (∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i *
        ((n + ℓ - i).choose (ℓ * j + s) : R)) * t ^ j := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
  have hS : ∀ j ∈ range (n + ℓ + 1),
      ((∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i *
        ((n + ℓ - i).choose (ℓ * j + s) : R)) * t ^ j) =
        (if j = 0 then (0 : R) else (n.choose (ℓ * (j - 1) + s) : R)) * t ^ j := by
    intro j _
    congr 1
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl]
      have hH1 := alternating_section_zero (ℓ := ℓ) (s := s) (N := n + ℓ) hs (by omega)
      have hcast := congrArg (fun z : ℤ => (z : R)) hH1
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, Int.cast_zero, mul_zero, zero_add] using hcast
    · rw [ite_eq_right hj0]
      by_cases hle : ℓ * j + s ≤ n + ℓ
      · have h := alternating_sum_choose_mul_choose_sub (ℓ := ℓ) (n := n + ℓ) (j := j)
          (s := s) hℓ (by omega) (by omega) hle
        have hcast := congrArg (fun z : ℤ => (z : R)) h
        simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast, Nat.add_sub_cancel] using hcast
      · simp only [not_le] at hle
        have hLHS : (∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i *
            ((n + ℓ - i).choose (ℓ * j + s) : R)) = 0 := by
          apply sum_eq_zero
          intro i _
          have h0 : (n + ℓ - i).choose (ℓ * j + s) = 0 :=
            Nat.choose_eq_zero_of_lt
              (by have hsub : n + ℓ - i ≤ n + ℓ := Nat.sub_le _ _; omega)
          rw [h0, Nat.cast_zero, mul_zero]
        have hRHS : (n.choose (ℓ * (j - 1) + s) : R) = 0 := by
          have hj1 : 1 ≤ j := by omega
          obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
          have e : 1 + j' - 1 = j' := by omega
          rw [e, Nat.choose_eq_zero_of_lt (by rw [mul_add, mul_one] at hle; omega),
            Nat.cast_zero]
        rw [hLHS, hRHS]
  have hLHS : (∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i *
        ∑ j ∈ range (n + ℓ - i + 1), ((n + ℓ - i).choose (ℓ * j + s) : R) * t ^ j) =
      ∑ r ∈ range (n + ℓ), (n.choose (ℓ * r + s) : R) * t ^ (r + 1) := by
    rw [sum_congr rfl hextend, hswap, sum_congr rfl hS, sum_range_succ']
    simp only [ite_true, zero_mul, add_zero]
    refine sum_congr rfl fun r _ => ?_
    rw [ite_eq_right (by omega : r + 1 ≠ 0), Nat.add_sub_cancel]
  have hRHS : t * ∑ j ∈ range (n + 1), (n.choose (ℓ * j + s) : R) * t ^ j =
      ∑ r ∈ range (n + 1), (n.choose (ℓ * r + s) : R) * t ^ (r + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [pow_succ']
    ring
  have hsub : (∑ r ∈ range (n + 1), (n.choose (ℓ * r + s) : R) * t ^ (r + 1)) =
      ∑ r ∈ range (n + ℓ), (n.choose (ℓ * r + s) : R) * t ^ (r + 1) := by
    apply sum_subset (range_mono (by omega))
    intro r _ hrn
    simp only [mem_range, not_lt] at hrn
    have h0 : n.choose (ℓ * r + s) = 0 :=
      Nat.choose_eq_zero_of_lt (by have h := hjle r; omega)
    rw [h0, Nat.cast_zero, zero_mul]
  rw [hLHS, hRHS, hsub, sub_self]

/-- **Generating function of the binomial section sums.** Let $R$ be a commutative ring, $t \in R$,
and let $\ell$ and $s$ be natural numbers with $s < \ell$. Put
$T_{\ell,s}(n; t) = \sum_{i=0}^{n} \binom{n}{\ell i + s} t^i$. Then, as formal power series in $x$
over $R$,
$$\Big( \sum_{n \ge 0} T_{\ell,s}(n; t) x^n \Big) \big( (1-x)^\ell - t x^\ell \big) =
\sum_{k=0}^{\ell-1} \Big( \sum_{i=0}^{k} (-1)^i \binom{\ell}{i} \sum_{r=0}^{k} \binom{k-i}{r\ell+s}
t^r \Big) x^k.$$
That is, the generating function of $T_{\ell,s}(n; t)$ is this polynomial divided by
$(1-x)^\ell - t x^\ell$.

The printed numerator in the source has $t^t$, a typo for $t^r$ ($r$ is the summation index), and
the range $s < \ell$ is the one of (4.4). For $s \ge \ell$ the identity fails: for $\ell = 1$,
$s = 1$, $t = 2$ the left side is $x/(1-x)$ and the right side is $0$.

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Theorem 4.5 (`fq-2024-florez11012023-thm-4.5`). -/
public theorem sectionBinomialSum_generatingFunction {R : Type*} [CommRing R] (t : R)
    {ℓ s : ℕ} (hs : s < ℓ) :
    PowerSeries.mk (fun n => ∑ i ∈ range (n + 1), (n.choose (ℓ * i + s) : R) * t ^ i) *
        ((1 - PowerSeries.X) ^ ℓ - PowerSeries.C t * PowerSeries.X ^ ℓ) =
      ∑ k ∈ range ℓ, PowerSeries.C (∑ i ∈ range (k + 1), (-1 : R) ^ i * (ℓ.choose i : R) *
        ∑ r ∈ range (k + 1), ((k - i).choose (r * ℓ + s) : R) * t ^ r) * PowerSeries.X ^ k := by
  have hℓ : 1 ≤ ℓ := by omega
  have hjle : ∀ j : ℕ, j ≤ ℓ * j + s := by
    intro j
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le hℓ
    rw [add_mul, one_mul]
    omega
  let T (n : ℕ) : R := ∑ i ∈ range (n + 1), (n.choose (ℓ * i + s) : R) * t ^ i
  let F := PowerSeries.mk T
  let a (i : ℕ) : R := (ℓ.choose i : R) * (-1) ^ i
  let b (k : ℕ) : R := ∑ i ∈ range (k + 1), (-1 : R) ^ i * (ℓ.choose i : R) *
        ∑ r ∈ range (k + 1), ((k - i).choose (r * ℓ + s) : R) * t ^ r
  have hpow : (1 - PowerSeries.X : PowerSeries R) ^ ℓ =
      ∑ i ∈ range (ℓ + 1), PowerSeries.C (a i) * PowerSeries.X ^ i := by
    rw [sub_eq_add_neg, add_comm, show -(PowerSeries.X : PowerSeries R) =
      PowerSeries.C (-1 : R) * PowerSeries.X by simp, add_pow]
    apply sum_congr rfl
    intro i _
    simp only [mul_pow, one_pow, mul_one, a, map_mul, map_pow, map_neg, map_one, map_natCast]
    ac_rfl
  have hcoeff (n i : ℕ) (c : R) :
      PowerSeries.coeff n (F * (PowerSeries.C c * PowerSeries.X ^ i)) =
        if i ≤ n then c * T (n - i) else 0 := by
    rw [← mul_assoc, PowerSeries.coeff_mul_X_pow']
    simp [F, mul_comm]
  have hinitial (n : ℕ) (hn : n < ℓ) :
      ∑ i ∈ range (n + 1), a i * T (n - i) = b n := by
    have hext : ∀ i ∈ range (n + 1),
        T (n - i) = ∑ r ∈ range (n + 1), ((n - i).choose (r * ℓ + s) : R) * t ^ r := by
      intro i hi
      simp only [T]
      have hform : ∀ j ∈ range (n - i + 1),
          ((n - i).choose (ℓ * j + s) : R) * t ^ j =
          ((n - i).choose (j * ℓ + s) : R) * t ^ j := by
        intro j _
        rw [mul_comm ℓ j]
      rw [sum_congr rfl hform]
      apply sum_subset (range_mono (by omega))
      intro r _ hrn
      simp only [mem_range, not_lt] at hrn
      have h0 : (n - i).choose (r * ℓ + s) = 0 :=
        Nat.choose_eq_zero_of_lt (by have h := hjle r; rw [mul_comm ℓ r] at h; omega)
      rw [h0, Nat.cast_zero, zero_mul]
    calc ∑ i ∈ range (n + 1), a i * T (n - i)
        = ∑ i ∈ range (n + 1), (-1 : R) ^ i * (ℓ.choose i : R) *
            ∑ r ∈ range (n + 1), ((n - i).choose (r * ℓ + s) : R) * t ^ r := by
          refine sum_congr rfl fun i hi => ?_
          rw [hext i hi]
          simp only [a]
          ring
      _ = b n := rfl
  change F * ((1 - PowerSeries.X) ^ ℓ - PowerSeries.C t * PowerSeries.X ^ ℓ) =
    ∑ k ∈ range ℓ, PowerSeries.C (b k) * PowerSeries.X ^ k
  ext n
  rw [hpow, mul_sub, mul_sum, map_sub, map_sum, map_sum, hcoeff]
  simp_rw [hcoeff, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : n < ℓ
  · rw [ite_eq_right (by omega : ¬ ℓ ≤ n), sub_zero]
    have hrhs : (∑ k ∈ range ℓ, if n = k then b k else 0) = b n := by
      rw [sum_eq_single n]
      · simp
      · intro k _ hk
        exact ite_eq_right (Ne.symm hk)
      · exact fun h => (h (mem_range.mpr hn)).elim
    rw [hrhs, ← hinitial n hn]
    calc
      _ = ∑ i ∈ range (n + 1), if i ≤ n then a i * T (n - i) else 0 := by
        symm
        apply sum_subset (range_mono (by omega))
        intro i _ hi
        exact ite_eq_right (by simpa [mem_range, Nat.lt_succ_iff] using hi)
      _ = _ := sum_congr rfl fun i hi => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))
  · have hn' : ℓ ≤ n := Nat.le_of_not_gt hn
    rw [ite_eq_left hn']
    have hrhs : (∑ k ∈ range ℓ, if n = k then b k else 0) = 0 := by
      apply sum_eq_zero
      intro k hk
      exact ite_eq_right (by have := mem_range.mp hk; omega)
    rw [hrhs]
    have hrec := sectionBinomialSum_recurrence t hs (n - ℓ)
    rw [Nat.sub_add_cancel hn'] at hrec
    change (∑ i ∈ range (ℓ + 1), a i * T (n - i)) - t * T (n - ℓ) = 0 at hrec
    rw [← hrec]
    congr 1
    apply sum_congr rfl
    intro i hi
    exact ite_eq_left (by have := mem_range.mp hi; omega)

end MetaMathlibExt
