/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
import MathlibExt.NumberTheory.EulerPrime
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Touchard’s congruence for odd perfect numbers

## References

* E. D. Yirdaw, [*Proving Touchard’s theorem from Euler’s form*](https://arxiv.org/abs/0804.0152v1),
  p. 1, equation (1) and the paragraph that follows.
-/

namespace MetaMathlibExt

open ArithmeticFunction Finset

private lemma three_dvd_sigma {p : ℕ} (hp : p.Prime) (h : p % 3 = 2) (j : ℕ) :
    3 ∣ sigma 1 (p ^ (2*j+1)) := by
  rw [sigma_one_apply_prime_pow hp]
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  have he : (p : ZMod 3) = -1 := (ZMod.natCast_eq_natCast_iff' p 2 3).mpr h
  rw [he]
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1+1 = (2*j+1+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      pow_succ (-1 : ZMod 3) (2*j+1+1)]
    ring

/-- **Touchard’s congruence for odd perfect numbers.** If $N$ is odd and perfect, then
$N\equiv1\pmod{12}$ or $N\equiv9\pmod{36}$.

Source: E. D. Yirdaw, [*Proving Touchard’s theorem from Euler’s form*](https://arxiv.org/abs/0804.0152v1),
p. 1, equation (1) and the paragraph that follows. -/
public theorem touchard_odd_perfect {N : ℕ} (ho : Odd N) (hperf : N.Perfect) :
    N % 12 = 1 ∨ N % 36 = 9 := by
  obtain ⟨p,k,m,hp,hN,hp₄,hk₄,hcop⟩ := euler_odd_perfect_form N ho hperf
  change p % 4 = 1 at hp₄
  change k % 4 = 1 at hk₄
  have hm : Odd m := by
    rw [hN, Nat.odd_mul, Nat.odd_pow_iff (by decide : 2 ≠ 0)] at ho; exact ho.2
  have hm₄ : m ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]; have h := Nat.odd_iff.mp hm
    rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h|h <;> rw [h]
  have h₄ : N % 4 = 1 := by
    rw [hN,Nat.mul_mod,Nat.pow_mod,hp₄,one_pow,hm₄]; decide
  have hp₃ : ¬3 ∣ p := fun h ↦ ((Nat.dvd_prime hp).mp h).elim (by decide) (by intro e; omega)
  by_cases h₃ : 3 ∣ N
  · right
    have hd : 3 ∣ m := by
      rw [hN] at h₃; rcases Nat.prime_three.dvd_mul.mp h₃ with H|H
      · exact False.elim (hp₃ (Nat.prime_three.dvd_of_dvd_pow H))
      · exact Nat.prime_three.dvd_of_dvd_pow H
    have h₉ : 9 ∣ N := hN ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
    omega
  · left
    have hp₁ : p % 3 = 1 := by
      by_contra! H
      obtain ⟨j,hj⟩ : ∃ j : ℕ, k = 2*j+1 := ⟨k/2,by omega⟩
      have hd : 3 ∣ sigma 1 (p^k) := hj ▸ three_dvd_sigma hp (by omega) j
      have hc := (hcop.pow_left k).pow_right 2
      have he : sigma 1 N = 2*N := by
        rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      nth_rw 1 [hN] at he
      rw [isMultiplicative_sigma.map_mul_of_coprime hc] at he
      have hh : 3 ∣ 2*N := he ▸ dvd_mul_of_dvd_left hd _
      exact (Nat.prime_three.dvd_mul.mp hh).elim (by decide) h₃
    have hm₃ : ¬3 ∣ m := by
      intro hd; exact h₃ (hN ▸ dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _)
    have h₁ : N % 3 = 1 := by
      rw [hN,Nat.mul_mod,Nat.pow_mod,hp₁,one_pow,Nat.pow_mod m]
      rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with h|h <;> rw [h] <;> decide
    omega

end MetaMathlibExt
