/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.DivisorCountParity
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Parity of divisor-power sums

## References

* MIT OpenCourseWare,
  [*18.781 Theory of Numbers*](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/),
  Spring 2012, Assignments, Problem Set 6, Problem 2.
-/

namespace MetaMathlibExt

open ArithmeticFunction Finset

private lemma two_power_odd (k a : ℕ) (hk : 0 < k) : Odd (sigma k (2 ^ a)) := by
  rw [sigma_apply_prime_pow Nat.prime_two, odd_sum_iff_odd_card_odd]
  have he : {j ∈ range (a+1) | Odd (2^(j*k))} = {0} := by
    ext j
    rcases j.eq_zero_or_pos with rfl | hj
    · simp
    · simp [hj.ne', Nat.odd_pow_iff (Nat.mul_pos hj hk).ne']
  simp [he]

private lemma odd_part {m : ℕ} (hm : Odd m) (k : ℕ) : Odd (sigma k m) ↔ IsSquare m := by
  rw [sigma_apply, odd_sum_iff_odd_card_odd, filter_true_of_mem]
  · exact Nat.odd_card_divisors_iff_isSquare (by obtain ⟨j,hj⟩ := hm; omega)
  · exact fun d hd ↦ (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)).pow

private lemma exponent_away_two (a m p : ℕ) (hm : 0 < m) (hp : p ≠ 2) :
    (2^a*m).factorization p = m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hm.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne hp]
  simp

/-- **Parity of the sum of divisor powers.** For positive integers $n,k$, the sum of the
$k$-th powers of the positive divisors of $n$ is odd if and only if $n$ is a square or twice
a square.

Source: MIT OpenCourseWare,
  [*18.781 Theory of Numbers*](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/),
Spring 2012, Assignments, Problem Set 6, Problem 2. -/
public theorem odd_sigma_iff_square_or_twice_square (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    Odd (sigma k n) ↔ IsSquare n ∨ ∃ t : ℕ, n = 2 * t^2 := by
  obtain ⟨a,m,hm,hn'⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hc := (Nat.coprime_two_left.mpr hm).pow_left a
  have hmp : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
  rw [hn', isMultiplicative_sigma.map_mul_of_coprime hc, Nat.odd_mul, odd_part hm,
    and_iff_right (two_power_odd k a hk)]
  constructor
  · rintro ⟨t,ht⟩
    rcases Nat.even_or_odd a with ⟨b,hb⟩|⟨b,hb⟩
    · left; exact ⟨2^b*t, by rw [hb,ht,pow_add]; ring⟩
    · right; exact ⟨2^b*t, by rw [hb,ht,pow_succ,two_mul b,pow_add]; ring⟩
  · intro h
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    by_cases h₂ : p=2
    · subst p
      have hd : ¬2 ∣ m := by have := Nat.odd_iff.mp hm; omega
      simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · rw [← exponent_away_two a m p hmp h₂]
      rcases h with h|⟨t,ht⟩
      · exact Nat.isSquare_iff_even_factorization.mp h p hp
      · have ht₀ : t ≠ 0 := by rintro rfl; simp_all
        rw [ht,show 2*t^2 = 2^1*t^2 by simp, exponent_away_two 1 _ _ (pow_pos (by omega) _) h₂]
        exact Nat.isSquare_iff_even_factorization.mp ⟨t,by ring⟩ p hp

/-- **A perfect number is neither a square nor twice a square.** If $n$ is a perfect
number, $n$ is not a square and there is no integer $t\ge0$ with $n=2t^2$.

Source: MIT OpenCourseWare,
  [*18.781 Theory of Numbers*](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/),
Spring 2012, Assignments, Problem Set 6, Problem 2.
The perfect-number obstruction is derived here by setting $k=1$ and using $\sigma(n)=2n$. -/
public theorem perfect_not_square_or_twice_square {n : ℕ} (h : n.Perfect) :
    ¬ (IsSquare n ∨ ∃ t : ℕ, n = 2 * t^2) := by
  intro he
  have ho := (odd_sigma_iff_square_or_twice_square n 1 h.2 (by decide)).mpr he
  rw [sigma_one_apply,(Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h, Nat.odd_iff] at ho
  omega

end MetaMathlibExt
