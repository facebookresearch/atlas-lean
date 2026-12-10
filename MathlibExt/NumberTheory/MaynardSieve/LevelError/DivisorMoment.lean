/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.PrimeCounting
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.Tactic

/-!
# A divisor moment over squarefree moduli

A polylogarithmic bound for $\sum_{q \le Q} \mu(q)^2 \tau(q)^c / \varphi(q)$, from the Euler
product over the primes up to $Q$ and Chebyshev's bound for the reciprocals of the primes.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), proof of Lemma 5.2.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

private theorem factorization_eq_one {q p : ℕ} (hq : Squarefree q) (hp : p ∈ q.primeFactors) :
    q.factorization p = 1 := by
  have h1 := hq.natFactorization_le_one p
  rw [← Nat.support_factorization] at hp
  have h2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  omega

private theorem card_divisors_pow_div_totient_eq {q : ℕ} (hq : Squarefree q) (c : ℕ) :
    (q.divisors.card : ℝ) ^ c / Nat.totient q =
      ∏ p ∈ q.primeFactors, (2 : ℝ) ^ c / ((p : ℝ) - 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hτ : (q.divisors.card : ℝ) = ∏ _p ∈ q.primeFactors, (2 : ℝ) := by
    rw [Nat.card_divisors hq0]
    push_cast
    exact Finset.prod_congr rfl fun p hp ↦ by rw [factorization_eq_one hq hp]; norm_num
  have hφ : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.totient_eq_prod_factorization hq0, Finsupp.prod, Nat.support_factorization]
    push_cast
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [factorization_eq_one hq hp, Nat.cast_sub hp1]
    simp
  rw [hτ, hφ, ← Finset.prod_pow, ← Finset.prod_div_distrib]

private theorem term_nonneg {p : ℕ} (hp : p.Prime) (c : ℕ) : 0 ≤ (2 : ℝ) ^ c / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply div_nonneg (by positivity); linarith

private theorem sum_le_prod (c Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ c / Nat.totient q ≤
      ∏ p ∈ Nat.primesLE Q, (1 + (2 : ℝ) ^ c / ((p : ℝ) - 1)) := by
  rw [Finset.prod_one_add]
  have hL : ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ c / Nat.totient q =
      ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, (2 : ℝ) ^ c / ((p : ℝ) - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hq
    · have hμ : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
      rw [hμ, one_mul, card_divisors_pow_div_totient_eq hq]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  have hinj : Set.InjOn Nat.primeFactors (((Icc 1 Q).filter Squarefree : Finset ℕ) : Set ℕ) := by
    intro m hm n hn hmn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hm hn
    rw [← Nat.prod_primeFactors_of_squarefree hm.2, ← Nat.prod_primeFactors_of_squarefree hn.2,
      hmn]
  have himg : ∑ t ∈ ((Icc 1 Q).filter Squarefree).image Nat.primeFactors,
      ∏ p ∈ t, (2 : ℝ) ^ c / ((p : ℝ) - 1) =
        ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, (2 : ℝ) ^ c / ((p : ℝ) - 1) :=
    Finset.sum_image hinj
  rw [hL, ← himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hq.1.2,
      Nat.prime_of_mem_primeFactors hp⟩
  · intro t ht _
    rw [Finset.mem_powerset] at ht
    exact Finset.prod_nonneg fun p hp ↦ term_nonneg (Nat.prime_of_mem_primesLE (ht hp)) c

private theorem prod_le_exp (c Q : ℕ) :
    ∏ p ∈ Nat.primesLE Q, (1 + (2 : ℝ) ^ c / ((p : ℝ) - 1)) ≤
      Real.exp (2 ^ (c + 1) * ∑ p ∈ Nat.primesLE Q, (p : ℝ)⁻¹) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
  · have := term_nonneg (Nat.prime_of_mem_primesLE hp) c; linarith
  · refine le_trans (by rw [add_comm]; exact Real.add_one_le_exp _) (Real.exp_le_exp.mpr ?_)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    rw [pow_succ, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    have := pow_pos (two_pos (α := ℝ)) c
    nlinarith

private theorem sum_inv_primesLE_two_le : ∑ p ∈ Nat.primesLE 2, (p : ℝ)⁻¹ ≤ 1 := by
  have hsub : Nat.primesLE 2 ⊆ {2} := by
    intro p hp
    have hp' := Nat.mem_primesLE.mp hp
    have := hp'.2.two_le
    rw [Finset.mem_singleton]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
  norm_num

private theorem sum_inv_primesLE_two_pow_two_pow (k : ℕ) :
    ∑ p ∈ Nat.primesLE (2 ^ 2 ^ k), (p : ℝ)⁻¹ ≤ 1 + 16 * k := by
  induction k with
  | zero => simpa using sum_inv_primesLE_two_le
  | succ k ih =>
    have hsub : Nat.primesLE (2 ^ 2 ^ k) ⊆ Nat.primesLE (2 ^ 2 ^ (k + 1)) :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
    rw [← Finset.sum_sdiff hsub]
    have hy : (1 : ℝ) < ((2 ^ 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_lt_two_pow (by positivity)
    have hz : (1 : ℝ) ≤ ((2 ^ 2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have hblock := Nat.sum_primesLE_sdiff_inv_le_log_div hy hz
    rw [Nat.floor_natCast, Nat.floor_natCast] at hblock
    have hlog : 8 * Real.log ((2 ^ 2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ 2 ^ k : ℕ) : ℝ) = 16 := by
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      push_cast
      rw [Real.log_pow, Real.log_pow, pow_succ]
      push_cast
      field_simp
      ring
    push_cast
    linarith

private theorem sum_inv_primesLE_le {Q : ℕ} :
    ∑ p ∈ Nat.primesLE Q, (p : ℝ)⁻¹ ≤ 1 + 16 * (Nat.log 2 (Nat.log 2 Q) + 1 : ℕ) := by
  refine le_trans ?_ (sum_inv_primesLE_two_pow_two_pow _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono ?_) fun _ _ _ ↦ by positivity
  have h1 := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) Q).le
  have h2 := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Nat.log 2 Q))
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

/-- **Polylogarithmic bound for a divisor moment over squarefree moduli.** For every natural
number $c$ there are real numbers $C \ge 0$ and $B \ge 0$ such that for every natural number
$Q \ge 2$,
$$\sum_{q=1}^{Q} \mu(q)^2 \, \frac{\tau(q)^c}{\varphi(q)} \le C (\log Q)^B,$$
where $\mu$ is the Möbius function, $\tau(q)$ is the number of positive divisors of $q$ and
$\varphi$ is Euler's totient function.

The proof bounds the sum by the Euler product $\prod_{p \le Q} (1 + 2^c/(p-1))$ and uses
Chebyshev's bound $\sum_{y < p \le y^2} 1/p \le 16$.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), proof of Lemma 5.2. -/
theorem exists_sum_moebius_sq_mul_card_divisors_pow_div_totient_le (c : ℕ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ Q : ℕ, 2 ≤ Q →
      ∑ q ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
          (q.divisors.card : ℝ) ^ c / Nat.totient q ≤ C * Real.log Q ^ B := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := 2 ^ (c + 5) / Real.log 2
  refine ⟨Real.exp (2 ^ (c + 1)) * (2 / Real.log 2) ^ t, t, by positivity, by positivity,
    fun Q hQ ↦ ?_⟩
  set k := Nat.log 2 (Nat.log 2 Q) + 1
  have hpos : 0 < Nat.log 2 Q := Nat.log_pos (by norm_num) hQ
  have hk : ((2 : ℝ) ^ k) ≤ 2 / Real.log 2 * Real.log Q := by
    have h1 : 2 ^ k ≤ 2 * Nat.log 2 Q := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hpos.ne')
    have h2 : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ Real.log Q := by
      have hp : 2 ^ Nat.log 2 Q ≤ Q := Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity : 0 < ((2 ^ Nat.log 2 Q : ℕ) : ℝ))
        (show ((2 ^ Nat.log 2 Q : ℕ) : ℝ) ≤ (Q : ℝ) by exact_mod_cast hp)
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hlog
    have h1' : (2 : ℝ) ^ k ≤ 2 * Nat.log 2 Q := by exact_mod_cast h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    nlinarith
  have hexp : Real.exp (2 ^ (c + 5) * k) = ((2 : ℝ) ^ k) ^ t := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    simp only [t]
    field_simp
  calc _ ≤ _ := sum_le_prod c Q
    _ ≤ _ := prod_le_exp c Q
    _ ≤ Real.exp (2 ^ (c + 1) * (1 + 16 * (k : ℕ))) := by
        gcongr
        exact sum_inv_primesLE_le
    _ = Real.exp (2 ^ (c + 1)) * ((2 : ℝ) ^ k) ^ t := by
        rw [← hexp, ← Real.exp_add]
        congr 1
        rw [pow_add, pow_add]
        ring
    _ ≤ Real.exp (2 ^ (c + 1)) * (2 / Real.log 2 * Real.log Q) ^ t := by
        gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (Real.log_natCast_nonneg Q)]
        ring

end MathlibExt.NumberTheory.MaynardSieve
