/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.NormNum.Prime

/-! # Two Wieferich primes that divide no prime-exponent Mersenne number -/

namespace MetaMathlibExt

private lemma no_factor {p k : ℕ} (ord : orderOf (2 : ZMod p) = k) (hk : k ≠ 1) (non : ¬k.Prime)
    {q : ℕ} (prime : q.Prime) : ¬p∣mersenne q := by
  intro D; have L : 1≤2^q := Nat.one_le_pow _ _ (by decide)
  have H := (ZMod.natCast_eq_natCast_iff (2^q) 1 p).mpr (((Nat.modEq_iff_dvd' L).mpr D).symm)
  rw [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at H
  have K := orderOf_dvd_of_pow_eq_one H; rw [ord] at K
  rcases prime.eq_one_or_self_of_dvd _ K with h|rfl
  · exact hk h
  · exact non prime

/-- **Two base-two Wieferich primes divide no Mersenne number of prime exponent.**
The numbers $1093$ and $3511$ are prime, and $2^{1092}\equiv1\pmod{1093^2}$ and
$2^{3510}\equiv1\pmod{3511^2}$: the Wieferich congruences hold modulo the squares of the
primes. Modulo the primes themselves, the multiplicative order of $2$ is exactly $364$
modulo $1093$ and exactly $1755$ modulo $3511$. Neither prime divides $2^q-1$ for any
prime $q$.

Source: K. Conrad, [*Wieferich primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/wieferich-primes.pdf),
§2, p. 1, and Remark 5.3, p. 4. The order certificates $364$ and $1755$ are derived here. -/
public theorem wieferich_pair_excluded_from_prime_exponent_mersennes :
    Nat.Prime 1093 ∧ Nat.Prime 3511 ∧ (2 : ZMod (1093 ^ 2)) ^ 1092 = 1 ∧
    (2 : ZMod (3511 ^ 2)) ^ 3510 = 1 ∧ orderOf (2 : ZMod 1093) = 364 ∧
    orderOf (2 : ZMod 3511) = 1755 ∧
    ∀ q : ℕ, q.Prime → ¬1093 ∣ mersenne q ∧ ¬3511 ∣ mersenne q := by
  have O : orderOf (2:ZMod 1093)=364 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel)
    intro p hp D
    have M := Nat.mem_primeFactors.mpr ⟨hp,D,(by decide : 364≠0)⟩
    have list : Nat.primeFactors 364={2,7,13} := by decide +kernel
    rw [list] at M; simp only [Finset.mem_insert,Finset.mem_singleton] at M
    rcases M with rfl|rfl|rfl <;> decide +kernel
  have O' : orderOf (2:ZMod 3511)=1755 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel)
    intro p hp D
    have M := Nat.mem_primeFactors.mpr ⟨hp,D,(by decide : 1755≠0)⟩
    have list : Nat.primeFactors 1755={3,5,13} := by decide +kernel
    rw [list] at M; simp only [Finset.mem_insert,Finset.mem_singleton] at M
    rcases M with rfl|rfl|rfl <;> decide +kernel
  have k : ¬Nat.Prime 364 := Nat.not_prime_mul (a:=2) (b:=182) (by decide) (by decide)
  have k' : ¬Nat.Prime 1755 := Nat.not_prime_mul (a:=3) (b:=585) (by decide) (by decide)
  exact ⟨by norm_num,by norm_num,by decide +kernel,by decide +kernel,O,O',fun _ h ↦
    ⟨no_factor O (by decide) k h,no_factor O' (by decide) k' h⟩⟩

end MetaMathlibExt
