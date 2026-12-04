/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Comparing prime-power divisors of factorials

The proofs are adapted from the Formal-Math repository's formalization of D. Levy,
*On the sizes of the maximal prime powers divisors of factorials* (2026), arXiv:2601.03414v3.

Levy proved eventual dominance for each smaller prime uniformly over all larger
primes, the corollary for the prime 2, and the sharp threshold for twin primes.
The explicit cutoff for arbitrary ordered prime pairs and the exact bad-set
characterization are extensions proved in the Formal-Math repository formalization.
-/

public section

namespace Nat

private theorem pow_add_two_sub_one_le_self_pow (j : ℕ) (hj : 2 ≤ j) :
    (j + 2) ^ (j - 1) ≤ j ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    let m := j * (j + 3)
    have hbase : (j + 1) * (j + 2) = m + 2 := by dsimp [m]; ring
    -- In the Bernoulli bound for `(m + 2)^j`, the linear term accounts for the factor `(j + 2)/(j + 1)`.
    have hbern := pow_add_mul_le_add_pow (R := ℕ) (a := m) (b := 2) (Nat.zero_le _) (Nat.zero_le _) j
    have hm : m ≤ 2 * j * (j + 1) := by dsimp [m]; nlinarith
    have hmPow : m ^ j = m ^ (j - 1) * m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hmul := Nat.mul_le_mul_left (m ^ (j - 1)) hm
    have hstep : (j + 2) * m ^ j ≤ (j + 1) * (m + 2) ^ j := calc
      _ ≤ (j + 1) * (m ^ j + j * m ^ (j - 1) * 2) := by
        rw [hmPow]
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ hbern
    have hsuccPow : (j + 2) ^ j = (j + 2) ^ (j - 1) * (j + 2) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hratio : j ^ j * (j + 3) ^ j ≤ (j + 1) ^ (j + 1) * (j + 2) ^ (j - 1) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < j + 2 by omega)
      calc
        _ = (j + 2) * m ^ j := by rw [← mul_pow]
        _ ≤ (j + 1) * (m + 2) ^ j := hstep
        _ = _ := by rw [← hbase, mul_pow, hsuccPow, pow_succ (j + 1) j]; ring
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := j) (by omega : 0 < j))
    exact hratio.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left ((j + 1) ^ (j + 1)) ih)

private theorem succ_pow_le_pow_succ {m k : ℕ} (hmk : k + 1 ≤ m) :
    (m + 1) ^ k ≤ m ^ (k + 1) := by
  have hm : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
  -- The Bernoulli lower bound for `m^(k + 1)` is `(m + 1)^k * (m - k)`.
  have hbern := pow_add_mul_le_add_pow (b := (-1 : ℤ)) hm (by omega) (k + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, add_neg_cancel_right, pow_succ] at hbern
  have hcoeff : (0 : ℤ) ≤ (m : ℤ) - (k : ℤ) - 1 := by omega
  have hrem := mul_nonneg (pow_nonneg hm k) hcoeff
  have hle : ((m : ℤ) + 1) ^ k ≤ (m : ℤ) ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  exact_mod_cast hle

private theorem pow_lt_pow_of_lt_mul_succ {p q j a : ℕ}
    (hj : 0 < j) (hja : j < a) (ha : a < p) (hblock : j * q < (a + 1) * p) :
    q ^ j < p ^ a := by
  have hp : 0 < p := by omega
  have hap : a + 1 ≤ p := by omega
  have hpow : (a + 1) ^ j ≤ j ^ j * p ^ (a - j) := by
    by_cases hjle : 2 * j ≤ a
    · calc
        (a + 1) ^ j ≤ p ^ j := Nat.pow_le_pow_left hap j
        _ ≤ p ^ (a - j) := Nat.pow_le_pow_right hp (by omega)
        _ ≤ j ^ j * p ^ (a - j) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hj)
    · have hbridge (b : ℕ) (hlo : j + 1 ≤ b) (hhi : b < 2 * j) :
          (b + 1) ^ (2 * j - b) ≤ (j + 2) ^ (j - 1) := by
        induction b, hlo using Nat.le_induction with
        | base => rw [show 2 * j - (j + 1) = j - 1 by omega]
        | succ b _ ih =>
          have he : 2 * j - (b + 1) + 1 = 2 * j - b := by omega
          have hstep := succ_pow_le_pow_succ (m := b + 1) (k := 2 * j - (b + 1)) (by omega)
          rw [he] at hstep
          exact hstep.trans (ih (by omega))
      have hsplit : j = (2 * j - a) + (a - j) := by omega
      calc
        (a + 1) ^ j = (a + 1) ^ (2 * j - a) * (a + 1) ^ (a - j) := by rw [← pow_add, ← hsplit]
        _ ≤ j ^ j * p ^ (a - j) := Nat.mul_le_mul
          ((hbridge a (by omega) (by omega)).trans (pow_add_two_sub_one_le_self_pow j (by omega)))
          (Nat.pow_le_pow_left hap _)
  apply (Nat.mul_lt_mul_left (Nat.pow_pos (n := j) hj)).mp
  calc
    j ^ j * q ^ j = (j * q) ^ j := (mul_pow ..).symm
    _ < ((a + 1) * p) ^ j := Nat.pow_lt_pow_left hblock hj.ne'
    _ = (a + 1) ^ j * p ^ j := mul_pow ..
    _ ≤ (j ^ j * p ^ (a - j)) * p ^ j := Nat.mul_le_mul_right _ hpow
    _ = j ^ j * p ^ a := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hja.le]

private theorem pow_factorization_factorial_le_pow_iff_exists_of_lt_sq {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : n < p ^ 2) :
    p ^ n.factorial.factorization p ≤ q ^ n.factorial.factorization q ↔
      ∃ j : ℕ, j * q ≤ n ∧ n < (j + 1) * p := by
  have hnq : n < q ^ 2 := hn.trans_le (Nat.pow_le_pow_left hpq.le _)
  rw [factorization_factorial hp (Nat.log_lt_of_lt_pow' (by norm_num) hn),
    factorization_factorial hq (Nat.log_lt_of_lt_pow' (by norm_num) hnq)]
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
  constructor
  · intro hbad
    have hle := Nat.div_le_div_left (a := n) hpq.le hp.pos
    have hfloor : n / p = n / q := by
      by_contra hne
      have hlt : n / q < n / p := lt_of_le_of_ne hle (Ne.symm hne)
      have hpow : q ^ (n / q) < p ^ (n / p) := by
        by_cases hz : n / q = 0
        · rw [hz, pow_zero]
          exact Nat.one_lt_pow (by omega) hp.one_lt
        · exact pow_lt_pow_of_lt_mul_succ (Nat.pos_of_ne_zero hz) hlt
            ((Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa only [pow_two] using hn))
            ((Nat.div_mul_le_self n q).trans_lt ((Nat.div_lt_iff_lt_mul hp.pos).1 (Nat.lt_succ_self _)))
      exact (not_le_of_gt hpow) hbad
    refine ⟨n / q, Nat.div_mul_le_self n q, ?_⟩
    rw [← hfloor]
    exact (Nat.div_lt_iff_lt_mul hp.pos).1 (Nat.lt_succ_self (n / p))
  · rintro ⟨j, hjq, hjp⟩
    have hdiv (r : ℕ) (hr : 0 < r) (hl : j * r ≤ n) (hu : n < (j + 1) * r) : n / r = j := by
      apply (Nat.div_eq_iff hr).2
      rw [Nat.add_mul, Nat.one_mul] at hu
      exact ⟨hl, by omega⟩
    rw [hdiv p hp.pos ((Nat.mul_le_mul_left j hpq.le).trans hjq) hjp,
      hdiv q hq.pos hjq (hjp.trans_le (Nat.mul_le_mul_left (j + 1) hpq.le))]
    exact Nat.pow_le_pow_left hpq.le j

end Nat

namespace FactorialPrimePowerComparison

open Nat

private theorem two_mul_mul_floor_ratio_aux
    (p A B : ℕ) (hp : 2 ≤ p) (hApos : 1 ≤ A) (hBle : B ≤ p - 1) :
    2 * p * ((A * p + B) * p + (p - 1)) ≤
      (2 * p ^ 2 - 1) * (A * (p + 1) + B) := by
  have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hAz : (1 : ℤ) ≤ A := by exact_mod_cast hApos
  have hp1 : 1 ≤ p := by omega
  have hBz' : (B : ℤ) ≤ (p - 1 : ℕ) := by exact_mod_cast hBle
  have hBz : (B : ℤ) ≤ (p : ℤ) - 1 := by
    simpa [Nat.cast_sub hp1] using hBz'
  have hkey_z :
      (2 : ℤ) * p * (((A : ℤ) * p + B) * p + (p - 1)) ≤
        (2 * (p : ℤ) ^ 2 - 1) * ((A : ℤ) * (p + 1) + B) := by
    have hcoeff : (0 : ℤ) ≤ 2 * (p : ℤ) ^ 2 - p - 1 := by nlinarith
    have hnonneg1 : (0 : ℤ) ≤
        ((A : ℤ) - 1) * (2 * (p : ℤ) ^ 2 - p - 1) := by
      exact mul_nonneg (sub_nonneg.mpr hAz) hcoeff
    have hnonneg2 : (0 : ℤ) ≤ (p : ℤ) - 1 - B := by linarith
    have hdiff :
        (2 * (p : ℤ) ^ 2 - 1) * ((A : ℤ) * (p + 1) + B) -
          2 * p * (((A : ℤ) * p + B) * p + (p - 1)) =
        ((A : ℤ) - 1) * (2 * (p : ℤ) ^ 2 - p - 1) +
          ((p : ℤ) - 1 - B) := by
      ring
    rw [← sub_nonneg, hdiff]
    exact add_nonneg hnonneg1 hnonneg2
  apply Int.ofNat_le.mp
  have hcoef : 1 ≤ 2 * p ^ 2 := by nlinarith [hp]
  change ((2 * p * ((A * p + B) * p + (p - 1)) : ℕ) : ℤ) ≤
    (((2 * p ^ 2 - 1) * (A * (p + 1) + B) : ℕ) : ℤ)
  norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_sub hp1, Nat.cast_sub hcoef]
  simpa [pow_two] using hkey_z

private theorem two_mul_mul_le_uniform_floor_ratio
    (p n : ℕ) (hp : 2 ≤ p) (hn : p ^ 2 ≤ n) :
    2 * p * n ≤ (2 * p ^ 2 - 1) * (n / p + n / p ^ 2) := by
  let a := n / p
  let A := n / p ^ 2
  let B := a % p
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ p := by omega
  have hAeq : a / p = A := by
    simp [a, A, Nat.div_div_eq_div_mul, pow_two]
  have ha : a = A * p + B := by
    calc
      a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
      _ = p * A + B := by rw [hAeq]
      _ = A * p + B := by rw [Nat.mul_comm p A]
  have hApos : 1 ≤ A :=
    Nat.div_pos hn (Nat.pow_pos (n := 2) hp0)
  have hBle : B ≤ p - 1 := by
    have hBlt : B < p := Nat.mod_lt a hp0
    omega
  have hnmod : n % p ≤ p - 1 := by
    have := Nat.mod_lt n hp0
    omega
  have hn_decomp : n = p * a + n % p := (Nat.div_add_mod n p).symm
  have hn_bound : n ≤ (A * p + B) * p + (p - 1) := by
    rw [hn_decomp, ha]
    nlinarith [hnmod]
  have hsum : n / p + n / p ^ 2 = A * (p + 1) + B := by
    change a + A = A * (p + 1) + B
    rw [ha]
    ring
  calc
    2 * p * n ≤ 2 * p * ((A * p + B) * p + (p - 1)) :=
      Nat.mul_le_mul_left (2 * p) hn_bound
    _ ≤ (2 * p ^ 2 - 1) * (A * (p + 1) + B) :=
      two_mul_mul_floor_ratio_aux p A B hp hApos hBle
    _ = (2 * p ^ 2 - 1) * (n / p + n / p ^ 2) := by rw [hsum]

private theorem sum_div_pow_le_factorization_factorial {p n : ℕ} (hp : p.Prime) (b : ℕ) :
    (∑ i ∈ Finset.Ico 1 b, n / p ^ i) ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p n < max b (Nat.log p n + 1) from
    (Nat.lt_succ_self _).trans_le (le_max_right _ _))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (le_max_left _ _))
    (fun _ _ _ => Nat.zero_le _)

private theorem factorial_prime_power_lt_of_certificate {p q A B n : ℕ} (hp : p.Prime)
    (hn : p ≤ n) (hB : 0 < B) (hbase : q ^ B < p ^ A)
    (hratio : A * n.factorial.factorization q ≤ B * n.factorial.factorization p) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  let a := n.factorial.factorization p
  let b := n.factorial.factorization q
  change q ^ b < p ^ a
  by_cases hb : b = 0
  · have ha : 0 < a := hp.factorization_pos_of_dvd (Nat.factorial_ne_zero n) (Nat.dvd_factorial hp.pos hn)
    rw [hb, pow_zero]
    exact Nat.one_lt_pow ha.ne' hp.one_lt
  · apply (Nat.pow_lt_pow_iff_left hB.ne').1
    calc
      (q ^ b) ^ B = (q ^ B) ^ b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b B]
      _ < (p ^ A) ^ b := Nat.pow_lt_pow_left hbase hb
      _ ≤ (p ^ a) ^ B := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm a B]
        exact Nat.pow_le_pow_right hp.pos hratio

private theorem tail_from_uniform_power_comparison {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hbase : q ^ (2 * p ^ 2 - 1) < p ^ (2 * p * (q - 1))) (hn : p ^ 2 ≤ n) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  have hp_sq := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) p
  have hB : 0 < 2 * p ^ 2 - 1 := by have := hp.two_le; omega
  refine factorial_prime_power_lt_of_certificate hp (hp_sq.trans hn) hB hbase ?_
  have hqUpper : (q - 1) * n.factorial.factorization q ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_of_le_div _ _ _ (Nat.factorization_factorial_le_div_pred hq n)
  have hLeg : n / p + n / p ^ 2 ≤ n.factorial.factorization p := by
    simpa [Finset.sum_Ico_succ_top] using sum_div_pow_le_factorization_factorial (n := n) hp 3
  calc
    2 * p * (q - 1) * n.factorial.factorization q
        = 2 * p * ((q - 1) * n.factorial.factorization q) := Nat.mul_assoc _ _ _
    _ ≤ 2 * p * n := Nat.mul_le_mul_left _ hqUpper
    _ ≤ (2 * p ^ 2 - 1) * (n / p + n / p ^ 2) := two_mul_mul_le_uniform_floor_ratio p n hp.two_le hn
    _ ≤ (2 * p ^ 2 - 1) * n.factorial.factorization p := Nat.mul_le_mul_left _ hLeg

private theorem factorial_prime_power_lt_of_factorization_eq_zero {p q n : ℕ}
    (hp : p.Prime) (hn : p ≤ n) (hq : n < q) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  rw [Nat.factorization_factorial_eq_zero_of_lt hq, pow_zero]
  exact Nat.one_lt_pow
    (hp.factorization_pos_of_dvd (Nat.factorial_ne_zero n) (Nat.dvd_factorial hp.pos hn)).ne' hp.one_lt

private theorem three_tail_finite {q n : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hlo : 9 ≤ n) (hhi : n < 18) :
    q ^ n.factorial.factorization q < (3 : ℕ) ^ n.factorial.factorization 3 := by
  by_cases hqn : q ≤ n
  · have hq5 := hq.five_le_of_ne_two_of_ne_three (by omega) (by omega)
    have hqlt : q < 18 := by omega
    have h3 : Nat.log 3 n < 3 := Nat.log_lt_of_lt_pow' (by norm_num) (by omega)
    have hqlog : Nat.log q n < 2 := Nat.log_lt_of_lt_pow' (by norm_num) (by nlinarith)
    rw [Nat.factorization_factorial Nat.prime_three h3, Nat.factorization_factorial hq hqlog]
    interval_cases n <;> interval_cases q
    all_goals norm_num at hq
    all_goals norm_num [Finset.sum_Ico_succ_top]
  · exact factorial_prime_power_lt_of_factorization_eq_zero Nat.prime_three (by omega) (by omega)

private theorem two_tail_finite_checked :
    ∀ n : Fin 16, 4 ≤ n.1 → ∀ q : Fin 16, q.1.Prime → 2 < q.1 →
      q.1 ^ n.1.factorial.factorization q.1 < (2 : ℕ) ^ n.1.factorial.factorization 2 := by
  intro n hn q hq hq2
  have hnq : Nat.log q.1 n.1 < 4 := Nat.log_lt_of_lt_pow' (by norm_num) <|
    n.isLt.trans_le (Nat.pow_le_pow_left (show 2 ≤ q.1 by omega) 4)
  have hn2 : Nat.log 2 n.1 < 4 := Nat.log_lt_of_lt_pow' (by norm_num) n.isLt
  rw [Nat.factorization_factorial hq hnq, Nat.factorization_factorial Nat.prime_two hn2]
  -- Evaluating the two three-term Legendre sums keeps the bounded kernel check small.
  revert hq2 hq hn q n
  decide +kernel

private theorem two_tail_finite {q n : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hlo : 4 ≤ n) (hhi : n < 16) :
    q ^ n.factorial.factorization q < (2 : ℕ) ^ n.factorial.factorization 2 := by
  by_cases hqn : q ≤ n
  · exact two_tail_finite_checked ⟨n, hhi⟩ hlo ⟨q, hqn.trans_lt hhi⟩ hq hq2
  · exact factorial_prime_power_lt_of_factorization_eq_zero Nat.prime_two (by omega) (by omega)

private theorem succ_pow_thirteen_le_three_mul (q : ℕ) (hq : 5 ≤ q) :
    (q + 1) ^ 13 ≤ 3 ^ 5 * q ^ 13 := by
  have hlin : 5 * (q + 1) ≤ 6 * q := by nlinarith
  have hpow : (5 * (q + 1)) ^ 13 ≤ (6 * q) ^ 13 := Nat.pow_le_pow_left hlin 13
  rw [mul_pow, mul_pow] at hpow
  have hconst : 6 ^ 13 ≤ 3 ^ 5 * 5 ^ 13 := by norm_num
  have hmul : 5 ^ 13 * (q + 1) ^ 13 ≤ 5 ^ 13 * (3 ^ 5 * q ^ 13) := by
    calc
      5 ^ 13 * (q + 1) ^ 13 ≤ 6 ^ 13 * q ^ 13 := hpow
      _ ≤ (3 ^ 5 * 5 ^ 13) * q ^ 13 := Nat.mul_le_mul_right (q ^ 13) hconst
      _ = 5 ^ 13 * (3 ^ 5 * q ^ 13) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by norm_num : 0 < 5 ^ 13)

private theorem three_power_comparison (q : ℕ) (hq : 5 ≤ q) :
    q ^ 13 < (3 : ℕ) ^ (5 * (q - 1)) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
      calc
        (q + 1) ^ 13 ≤ 3 ^ 5 * q ^ 13 := succ_pow_thirteen_le_three_mul q hq
        _ < 3 ^ 5 * 3 ^ (5 * (q - 1)) :=
          (Nat.mul_lt_mul_left (by norm_num : 0 < 3 ^ 5)).mpr ih
        _ = 3 ^ (5 * ((q + 1) - 1)) := by
          rw [← pow_add]
          congr 1
          omega

private theorem succ_pow_twentyThree_le_two_mul (q : ℕ) (hq : 3 ≤ q) :
    (q + 1) ^ 23 ≤ 2 ^ 19 * q ^ 23 := by
  have hlin : 3 * (q + 1) ≤ 4 * q := by nlinarith
  have hpow : (3 * (q + 1)) ^ 23 ≤ (4 * q) ^ 23 := Nat.pow_le_pow_left hlin 23
  rw [mul_pow, mul_pow] at hpow
  have hconst : 4 ^ 23 ≤ 2 ^ 19 * 3 ^ 23 := by norm_num
  have hmul : 3 ^ 23 * (q + 1) ^ 23 ≤ 3 ^ 23 * (2 ^ 19 * q ^ 23) := by
    calc
      3 ^ 23 * (q + 1) ^ 23 ≤ 4 ^ 23 * q ^ 23 := hpow
      _ ≤ (2 ^ 19 * 3 ^ 23) * q ^ 23 := Nat.mul_le_mul_right (q ^ 23) hconst
      _ = 3 ^ 23 * (2 ^ 19 * q ^ 23) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by norm_num : 0 < 3 ^ 23)

private theorem two_power_comparison (q : ℕ) (hq : 3 ≤ q) :
    q ^ 23 < (2 : ℕ) ^ (19 * (q - 1)) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
      calc
        (q + 1) ^ 23 ≤ 2 ^ 19 * q ^ 23 := succ_pow_twentyThree_le_two_mul q hq
        _ < 2 ^ 19 * 2 ^ (19 * (q - 1)) :=
          (Nat.mul_lt_mul_left (by norm_num : 0 < 2 ^ 19)).mpr ih
        _ = 2 ^ (19 * ((q + 1) - 1)) := by
          rw [← pow_add]
          congr 1
          omega

private theorem three_tail {q n : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hn : 3 ^ 2 ≤ n) :
    q ^ n.factorial.factorization q < (3 : ℕ) ^ n.factorial.factorization 3 := by
  by_cases hnlarge : 18 ≤ n
  · have hq5 := hq.five_le_of_ne_two_of_ne_three (by omega) (by omega)
    refine factorial_prime_power_lt_of_certificate Nat.prime_three (by omega)
      (by norm_num) (three_power_comparison q hq5) ?_
    have hqUpper : (q - 1) * n.factorial.factorization q ≤ n := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_of_le_div _ _ _ (Nat.factorization_factorial_le_div_pred hq n)
    have hLeg : n / 3 + n / 9 ≤ n.factorial.factorization 3 := by
      simpa [Finset.sum_Ico_succ_top] using sum_div_pow_le_factorization_factorial (n := n) Nat.prime_three 3
    have hFloor : 5 * n ≤ 13 * (n / 3 + n / 9) := by omega
    calc
      5 * (q - 1) * n.factorial.factorization q
          = 5 * ((q - 1) * n.factorial.factorization q) := Nat.mul_assoc _ _ _
      _ ≤ 5 * n := Nat.mul_le_mul_left _ hqUpper
      _ ≤ 13 * (n / 3 + n / 9) := hFloor
      _ ≤ 13 * n.factorial.factorization 3 := Nat.mul_le_mul_left _ hLeg
  · exact three_tail_finite hq hq3 (by omega) (by omega)

private theorem two_tail {q n : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hn : 2 ^ 2 ≤ n) :
    q ^ n.factorial.factorization q < (2 : ℕ) ^ n.factorial.factorization 2 := by
  by_cases hnlarge : 16 ≤ n
  · refine factorial_prime_power_lt_of_certificate Nat.prime_two (by omega)
      (by norm_num) (two_power_comparison q (by omega)) ?_
    have hqUpper : (q - 1) * n.factorial.factorization q ≤ n := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_of_le_div _ _ _ (Nat.factorization_factorial_le_div_pred hq n)
    have hLeg : n / 2 + n / 4 + n / 8 + n / 16 ≤ n.factorial.factorization 2 := by
      simpa [Finset.sum_Ico_succ_top] using sum_div_pow_le_factorization_factorial (n := n) Nat.prime_two 5
    have hFloor : 19 * n ≤ 23 * (n / 2 + n / 4 + n / 8 + n / 16) := by omega
    calc
      19 * (q - 1) * n.factorial.factorization q
          = 19 * ((q - 1) * n.factorial.factorization q) := Nat.mul_assoc _ _ _
      _ ≤ 19 * n := Nat.mul_le_mul_left _ hqUpper
      _ ≤ 23 * (n / 2 + n / 4 + n / 8 + n / 16) := hFloor
      _ ≤ 23 * n.factorial.factorization 2 := Nat.mul_le_mul_left _ hLeg
  · exact two_tail_finite hq hq2 (by omega) (by omega)

private theorem two_lt_log_nat_of_eleven_le (p : ℕ) (hp : 11 ≤ p) :
    (2 : ℝ) < Real.log (p : ℝ) := by
  have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Real.lt_log_iff_exp_lt (by linarith), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  calc
    Real.exp 1 * Real.exp 1 < 3 * 3 :=
      mul_lt_mul Real.exp_one_lt_three Real.exp_one_lt_three.le (Real.exp_pos 1) (by norm_num)
    _ < (p : ℝ) := by linarith

private theorem log_add_sub_log_le_div (x c : ℕ) (hx : 0 < x) :
    Real.log ((x + c : ℕ) : ℝ) - Real.log (x : ℝ) ≤ (c : ℝ) / x := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxcR : (0 : ℝ) < (x + c : ℕ) := by exact_mod_cast (by omega : 0 < x + c)
  have hdivpos : (0 : ℝ) < ((x + c : ℕ) : ℝ) / x := div_pos hxcR hxR
  have h := Real.log_le_sub_one_of_pos hdivpos
  rw [Real.log_div hxcR.ne' hxR.ne'] at h
  have heq : (((x + c : ℕ) : ℝ) / x - 1) = (c : ℝ) / x := by
    field_simp [hxR.ne']
    norm_num only [Nat.cast_add]
    ring
  rwa [heq] at h

private theorem base_power_comparison_of_eleven (p : ℕ) (hp : 11 ≤ p) :
    (p + 2) ^ (2 * p ^ 2 - 1) < p ^ (2 * p * ((p + 2) - 1)) := by
  let B := 2 * p ^ 2 - 1
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp_log : (2 : ℝ) < Real.log (p : ℝ) := two_lt_log_nat_of_eleven_le p hp
  have hBpos : 0 < B := by
    dsimp [B]
    have hs : 1 < 2 * p ^ 2 := by nlinarith [sq_pos_of_pos hp0]
    omega
  have hBnonnegR : (0 : ℝ) ≤ B := by exact_mod_cast (Nat.zero_le B)
  have hdiff := log_add_sub_log_le_div p 2 hp0
  have hmain : (B : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) <
      (2 * p * ((p + 2) - 1) : ℕ) * Real.log (p : ℝ) := by
    have hlogle : Real.log ((p + 2 : ℕ) : ℝ) ≤ Real.log (p : ℝ) + (2 : ℝ) / p := by
      linarith
    have hmul_le : (B : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) ≤
        (B : ℝ) * (Real.log (p : ℝ) + (2 : ℝ) / p) := by
      exact mul_le_mul_of_nonneg_left hlogle hBnonnegR
    have hgap : (B : ℝ) * ((2 : ℝ) / p) < (2 * p + 1 : ℕ) * Real.log (p : ℝ) := by
      have hfrac : (B : ℝ) * ((2 : ℝ) / p) < (2 * p + 1 : ℕ) * (2 : ℝ) := by
        rw [show (B : ℝ) * ((2 : ℝ) / p) = (2 * B : ℝ) / p by ring]
        rw [div_lt_iff₀ hpR]
        dsimp [B]
        norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
          Nat.cast_sub (by nlinarith : 1 ≤ 2 * p ^ 2)]
        nlinarith [show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp0]
      exact lt_of_lt_of_le hfrac (mul_le_mul_of_nonneg_left hp_log.le (by positivity))
    calc
      (B : ℝ) * Real.log ((p + 2 : ℕ) : ℝ)
          ≤ (B : ℝ) * (Real.log (p : ℝ) + (2 : ℝ) / p) := hmul_le
      _ = (B : ℝ) * Real.log (p : ℝ) + (B : ℝ) * ((2 : ℝ) / p) := by ring
      _ < (B : ℝ) * Real.log (p : ℝ) + (2 * p + 1 : ℕ) * Real.log (p : ℝ) := by
            gcongr
      _ = (2 * p * ((p + 2) - 1) : ℕ) * Real.log (p : ℝ) := by
            have hexp : B + (2 * p + 1) = 2 * p * ((p + 2) - 1) := by
              dsimp [B]
              rw [show 2 * p * (p + 1) = 2 * p ^ 2 + 2 * p by ring]
              have hsub : 1 ≤ 2 * p ^ 2 := by nlinarith [sq_pos_of_pos hp0]
              omega
            rw [← add_mul, ← Nat.cast_add, hexp]
  have hreal : (((p + 2) ^ B : ℕ) : ℝ) < (p ^ (2 * p * ((p + 2) - 1)) : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_pow]
    rw [← Real.log_lt_log_iff]
    · rw [Real.log_pow, Real.log_pow]
      exact hmain
    · positivity
    · positivity
  exact_mod_cast hreal

private theorem step_power_comparison_of_eleven (p q : ℕ) (hp : 11 ≤ p) (hq : p + 2 ≤ q) :
    (q + 1) ^ (2 * p ^ 2 - 1) < p ^ (2 * p) * q ^ (2 * p ^ 2 - 1) := by
  let B := 2 * p ^ 2 - 1
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hp_log : (2 : ℝ) < Real.log (p : ℝ) := two_lt_log_nat_of_eleven_le p hp
  have hBnonnegR : (0 : ℝ) ≤ B := by exact_mod_cast (Nat.zero_le B)
  have hdiff := log_add_sub_log_le_div q 1 hq0
  have hmain : (B : ℝ) * Real.log ((q + 1 : ℕ) : ℝ) <
      (2 * p : ℕ) * Real.log (p : ℝ) + (B : ℝ) * Real.log (q : ℝ) := by
    have hlogle : Real.log ((q + 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) + (1 : ℝ) / q := by
      linarith
    have hmul_le : (B : ℝ) * Real.log ((q + 1 : ℕ) : ℝ) ≤
        (B : ℝ) * (Real.log (q : ℝ) + (1 : ℝ) / q) := by
      exact mul_le_mul_of_nonneg_left hlogle hBnonnegR
    have hgap : (B : ℝ) * ((1 : ℝ) / q) < (2 * p : ℕ) * Real.log (p : ℝ) := by
      have hqgeR : (((p + 2 : ℕ) : ℝ) ≤ (q : ℝ)) := by exact_mod_cast hq
      have hfrac_le : (B : ℝ) * ((1 : ℝ) / q) ≤
          (B : ℝ) * ((1 : ℝ) / (p + 2 : ℕ)) := by
        have hrecip : (1 : ℝ) / q ≤ (1 : ℝ) / ((p + 2 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hqgeR
        exact mul_le_mul_of_nonneg_left hrecip hBnonnegR
      have hfrac_lt : (B : ℝ) * ((1 : ℝ) / ((p + 2 : ℕ) : ℝ)) < (2 * p : ℕ) * (2 : ℝ) := by
        rw [show (B : ℝ) * ((1 : ℝ) / ((p + 2 : ℕ) : ℝ)) =
          (B : ℝ) / (p + 2 : ℕ) by ring]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((p + 2 : ℕ) : ℝ))]
        dsimp [B]
        norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
          Nat.cast_sub (by nlinarith : 1 ≤ 2 * p ^ 2)]
        nlinarith [show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp0]
      exact lt_of_le_of_lt hfrac_le (lt_of_lt_of_le hfrac_lt
        (mul_le_mul_of_nonneg_left hp_log.le (by positivity)))
    calc
      (B : ℝ) * Real.log ((q + 1 : ℕ) : ℝ)
          ≤ (B : ℝ) * (Real.log (q : ℝ) + (1 : ℝ) / q) := hmul_le
      _ = (B : ℝ) * Real.log (q : ℝ) + (B : ℝ) * ((1 : ℝ) / q) := by ring
      _ < (B : ℝ) * Real.log (q : ℝ) + (2 * p : ℕ) * Real.log (p : ℝ) := by gcongr
      _ = (2 * p : ℕ) * Real.log (p : ℝ) + (B : ℝ) * Real.log (q : ℝ) := by ring
  have hreal : (((q + 1) ^ B : ℕ) : ℝ) < ((p ^ (2 * p) * q ^ B : ℕ) : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [← Real.log_lt_log_iff]
    · rw [Real.log_pow, Real.log_mul, Real.log_pow, Real.log_pow]
      · simpa only [Nat.cast_add, Nat.cast_one] using hmain
      · positivity
      · positivity
    · positivity
    · positivity
  exact_mod_cast hreal

private theorem large_power_comparison_of_eleven
    (p q : ℕ) (hp : 11 ≤ p) (hq : p + 2 ≤ q) :
    q ^ (2 * p ^ 2 - 1) < p ^ (2 * p * (q - 1)) := by
  induction q, hq using Nat.le_induction with
  | base =>
      simpa using base_power_comparison_of_eleven p hp
  | succ q hq ih =>
      let B := 2 * p ^ 2 - 1
      have hp0 : 0 < p := by omega
      have hstep : (q + 1) ^ B < p ^ (2 * p) * q ^ B :=
        step_power_comparison_of_eleven p q hp hq
      calc
        (q + 1) ^ B < p ^ (2 * p) * q ^ B := hstep
        _ < p ^ (2 * p) * p ^ (2 * p * (q - 1)) :=
          (Nat.mul_lt_mul_left (show 0 < p ^ (2 * p) from Nat.pow_pos hp0)).mpr ih
        _ = p ^ (2 * p * ((q + 1) - 1)) := by
          rw [← pow_add]
          congr 1
          have hqpos : 0 < q := by omega
          rw [show (q + 1) - 1 = q by omega]
          rw [show 2 * p * q = 2 * p * (q - 1) + 2 * p by
            rw [← Nat.mul_succ]
            have : (q - 1).succ = q := Nat.succ_pred_eq_of_pos hqpos
            rw [this]]
          omega

private theorem five_step_power (q : ℕ) (hq : 7 ≤ q) :
    (q + 1) ^ 49 < 5 ^ 10 * q ^ 49 := by
  have hlin : 7 * (q + 1) ≤ 8 * q := by nlinarith
  have hpow : (7 * (q + 1)) ^ 49 ≤ (8 * q) ^ 49 := Nat.pow_le_pow_left hlin 49
  rw [mul_pow, mul_pow] at hpow
  have hconst : 8 ^ 49 < 5 ^ 10 * 7 ^ 49 := by norm_num
  have hmul : 7 ^ 49 * (q + 1) ^ 49 < 7 ^ 49 * (5 ^ 10 * q ^ 49) := by
    calc
      7 ^ 49 * (q + 1) ^ 49 ≤ 8 ^ 49 * q ^ 49 := hpow
      _ < (5 ^ 10 * 7 ^ 49) * q ^ 49 :=
          (Nat.mul_lt_mul_right (show 0 < q ^ 49 from Nat.pow_pos (by omega : 0 < q))).mpr hconst
      _ = 7 ^ 49 * (5 ^ 10 * q ^ 49) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem five_power_comparison (q : ℕ) (hq : 7 ≤ q) :
    q ^ 49 < (5 : ℕ) ^ (10 * (q - 1)) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
      calc
        (q + 1) ^ 49 < 5 ^ 10 * q ^ 49 := five_step_power q hq
        _ < 5 ^ 10 * 5 ^ (10 * (q - 1)) :=
          (Nat.mul_lt_mul_left (by norm_num : 0 < 5 ^ 10)).mpr ih
        _ = 5 ^ (10 * ((q + 1) - 1)) := by
          rw [← pow_add]
          congr 1
          have hqpos : 0 < q := by omega
          rw [show (q + 1) - 1 = q by omega]
          rw [show 10 * q = 10 * (q - 1) + 10 by
            rw [← Nat.mul_succ]
            have : (q - 1).succ = q := Nat.succ_pred_eq_of_pos hqpos
            rw [this]]
          rw [Nat.add_comm]

private theorem seven_step_power (q : ℕ) (hq : 11 ≤ q) :
    (q + 1) ^ 97 < 7 ^ 14 * q ^ 97 := by
  have hlin : 11 * (q + 1) ≤ 12 * q := by nlinarith
  have hpow : (11 * (q + 1)) ^ 97 ≤ (12 * q) ^ 97 := Nat.pow_le_pow_left hlin 97
  rw [mul_pow, mul_pow] at hpow
  have hconst : 12 ^ 97 < 7 ^ 14 * 11 ^ 97 := by norm_num
  have hmul : 11 ^ 97 * (q + 1) ^ 97 < 11 ^ 97 * (7 ^ 14 * q ^ 97) := by
    calc
      11 ^ 97 * (q + 1) ^ 97 ≤ 12 ^ 97 * q ^ 97 := hpow
      _ < (7 ^ 14 * 11 ^ 97) * q ^ 97 :=
          (Nat.mul_lt_mul_right (show 0 < q ^ 97 from Nat.pow_pos (by omega : 0 < q))).mpr hconst
      _ = 11 ^ 97 * (7 ^ 14 * q ^ 97) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem seven_power_comparison (q : ℕ) (hq : 11 ≤ q) :
    q ^ 97 < (7 : ℕ) ^ (14 * (q - 1)) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
      calc
        (q + 1) ^ 97 < 7 ^ 14 * q ^ 97 := seven_step_power q hq
        _ < 7 ^ 14 * 7 ^ (14 * (q - 1)) :=
          (Nat.mul_lt_mul_left (by norm_num : 0 < 7 ^ 14)).mpr ih
        _ = 7 ^ (14 * ((q + 1) - 1)) := by
          rw [← pow_add]
          congr 1
          have hqpos : 0 < q := by omega
          rw [show (q + 1) - 1 = q by omega]
          rw [show 14 * q = 14 * (q - 1) + 14 by
            rw [← Nat.mul_succ]
            have : (q - 1).succ = q := Nat.succ_pred_eq_of_pos hqpos
            rw [this]]
          rw [Nat.add_comm]

private theorem two_le_prime_gap_of_five_le
    (p q : ℕ) (hpPrime : p.Prime) (hqPrime : q.Prime) (hp : 5 ≤ p) (hpq : p < q) :
    p + 2 ≤ q := by
  by_contra hnot
  have hqle : q ≤ p + 1 := by omega
  have hqeq : q = p + 1 := by omega
  have hpodd : Odd p := hpPrime.odd_of_ne_two (by omega)
  have hqodd : Odd q := hqPrime.odd_of_ne_two (by omega)
  rcases hpodd with ⟨a, rfl⟩
  rcases hqodd with ⟨b, hb⟩
  omega

private theorem prime_ge_eleven_of_five_le_of_ne_five_of_ne_seven
    (p : ℕ) (hpPrime : p.Prime) (hp : 5 ≤ p) (hp5 : p ≠ 5) (hp7 : p ≠ 7) :
    11 ≤ p := by
  by_contra hnot
  have hp_lt : p < 11 := by omega
  interval_cases p <;> norm_num at hpPrime
  all_goals contradiction

private theorem large_prime_power_comparison
    (p q : ℕ) (hpPrime : p.Prime) (hqPrime : q.Prime) (hp : 5 ≤ p) (hpq : p < q) :
    q ^ (2 * p ^ 2 - 1) < p ^ (2 * p * (q - 1)) := by
  have hgap : p + 2 ≤ q := two_le_prime_gap_of_five_le p q hpPrime hqPrime hp hpq
  by_cases hp5 : p = 5
  · subst p
    simpa using five_power_comparison q hgap
  · by_cases hp7 : p = 7
    · subst p
      have hq11 : 11 ≤ q := by
        by_contra hnot
        have hq_lt : q < 11 := by omega
        interval_cases q <;> norm_num at hqPrime
      simpa using seven_power_comparison q hq11
    · have hp11 : 11 ≤ p := prime_ge_eleven_of_five_le_of_ne_five_of_ne_seven p hpPrime hp hp5 hp7
      exact large_power_comparison_of_eleven p q hp11 hgap

end FactorialPrimePowerComparison

namespace Nat

/-- At and above the square of the smaller prime, its prime-power part of `n!`
is strictly larger than the larger prime's part. -/
theorem pow_factorization_factorial_lt_of_sq_le {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : p ^ 2 ≤ n) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  by_cases hp2 : p = 2
  · subst p
    exact FactorialPrimePowerComparison.two_tail hq hpq hn
  by_cases hp3 : p = 3
  · subst p
    exact FactorialPrimePowerComparison.three_tail hq hpq hn
  exact FactorialPrimePowerComparison.tail_from_uniform_power_comparison hp hq
    (FactorialPrimePowerComparison.large_prime_power_comparison p q hp hq
      (hp.five_le_of_ne_two_of_ne_three hp2 hp3) hpq) hn

private theorem mul_sub_lt_of_mul_lt_succ_mul {p q j : ℕ}
    (hpq : p ≤ q) (hblock : j * q < (j + 1) * p) : j * (q - p) < p := by
  have hsplit : j * p + j * (q - p) = j * q := by rw [← Nat.mul_add, Nat.add_sub_of_le hpq]
  rw [Nat.add_mul, Nat.one_mul] at hblock
  omega

/-- For primes `p < q`, the `p`-part of `n!` is at most the `q`-part exactly when `n`
lies in an interval `[j * q, (j + 1) * p)`. Index `j = 0` gives the initial interval `n < p`. -/
theorem pow_factorization_factorial_le_pow_iff_exists {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    p ^ n.factorial.factorization p ≤ q ^ n.factorial.factorization q ↔
      ∃ j : ℕ, j * q ≤ n ∧ n < (j + 1) * p := by
  by_cases hn : n < p ^ 2
  · exact pow_factorization_factorial_le_pow_iff_exists_of_lt_sq hp hq hpq hn
  have hsq : p ^ 2 ≤ n := Nat.le_of_not_gt hn
  constructor
  · exact fun hbad => ((pow_factorization_factorial_lt_of_sq_le hp hq hpq hsq).not_ge hbad).elim
  · rintro ⟨j, hjq, hjp⟩
    have hgap := mul_sub_lt_of_mul_lt_succ_mul hpq.le (hjq.trans_lt hjp)
    have hjle : j ≤ j * (q - p) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left j (show 1 ≤ q - p by omega)
    have hend : (j + 1) * p ≤ p ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right p (by omega)
    exact (hn (hjp.trans_le hend)).elim

/-- For primes `p < q`, the `p`-part of `n!` is strictly larger than the `q`-part
at and above the cutoff `p * ⌈p / (q - p)⌉`. -/
theorem pow_factorization_factorial_lt_of_mul_ceilDiv_le {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : p * (p ⌈/⌉ (q - p)) ≤ n) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  by_contra! hbad
  obtain ⟨j, hjq, hjp⟩ := (pow_factorization_factorial_le_pow_iff_exists hp hq hpq).1 hbad
  have hgap := mul_sub_lt_of_mul_lt_succ_mul hpq.le (hjq.trans_lt hjp)
  have hj : j < p ⌈/⌉ (q - p) := by
    by_contra! hj
    have h := (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt hpq)).1 hj
    rw [Nat.mul_comm] at h
    omega
  have hend : (j + 1) * p ≤ p * (p ⌈/⌉ (q - p)) := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left p (show j + 1 ≤ p ⌈/⌉ (q - p) by omega)
  exact (not_lt_of_ge (hend.trans hn)) hjp

/-- For primes `p < q`, the `p`-part of `n!` is at most the `q`-part immediately before the cutoff
`p * ⌈p / (q - p)⌉`. -/
theorem pow_factorization_factorial_ceilDiv_sub_one_le {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    p ^ (p * (p ⌈/⌉ (q - p)) - 1).factorial.factorization p ≤
      q ^ (p * (p ⌈/⌉ (q - p)) - 1).factorial.factorization q := by
  let k := p ⌈/⌉ (q - p)
  have hk : 0 < k := by
    have h := (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt hpq) (b := p) (c := 0)).1
    exact Nat.pos_of_ne_zero fun hz => hp.ne_zero (by simpa using h hz.le)
  have hgap : (k - 1) * (q - p) < p := by
    by_contra! hgap
    have h : k ≤ k - 1 := (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt hpq)).2
      (by simpa only [Nat.mul_comm] using hgap)
    omega
  have hks : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hpk : 0 < p * k := Nat.mul_pos hp.pos hk
  have hstart : (k - 1) * q < p * k := calc
    _ = (k - 1) * p + (k - 1) * (q - p) := by rw [← Nat.mul_add, Nat.add_sub_of_le hpq.le]
    _ < (k - 1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ = p * k := by rw [hks, Nat.mul_comm]
  change p ^ (p * k - 1).factorial.factorization p ≤ q ^ (p * k - 1).factorial.factorization q
  refine (pow_factorization_factorial_le_pow_iff_exists hp hq hpq).2 ⟨k - 1, by omega, ?_⟩
  rw [hks, Nat.mul_comm k p]
  omega

end Nat
