/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

/-!
# The cyclotomic primality criterion for generalized Proth numbers

## References

* J. M. Grau and A. M. Oller-Marcén, *A primality test for $Kp^n+1$ numbers*, Theorems 5–6.
-/

namespace NumberTheory
open Polynomial

private lemma cycl_relation {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] (x : R) :
    (cyclotomic p R).eval x * (x - 1) = x ^ p - 1 := by
  simpa only [eval_mul, eval_sub, eval_X, eval_pow, eval_one] using
    congrArg (Polynomial.eval x) (cyclotomic_prime_mul_X_sub_one R p)

private lemma prime_of_vanishing {N K p e : ℕ} (hp : p.Prime) (hK : 0 < K)
    (hsize : K < p ^ (e + 1)) (hn : N = K * p ^ (e + 1) + 1) (a : ZMod N)
    (h : (cyclotomic p (ZMod N)).eval (a ^ (K * p ^ e)) = 0) : N.Prime := by
  have : Fact p.Prime := ⟨hp⟩
  have hn₁ : 1 < N := by have := pow_pos hp.pos (e + 1); nlinarith
  let q := N.minFac
  have hq := Nat.minFac_prime hn₁.ne'
  have : Fact q.Prime := ⟨hq⟩
  let f := ZMod.castHom (Nat.minFac_dvd N) (ZMod q)
  let b := f a ^ K
  have hqzero : (cyclotomic p (ZMod q)).eval (b ^ (p ^ e)) = 0 := by
    have he := congrArg f h
    simpa only [← eval_map_apply, map_cyclotomic, map_pow, map_zero, b, pow_mul] using he
  have hpq : (p : ZMod q) ≠ 0 := by
    intro he
    have hqp := (ZMod.natCast_eq_zero_iff p q).mp he
    have hqeq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    have hd : p ∣ N := hqeq ▸ Nat.minFac_dvd N
    rw [hn, pow_succ, ← mul_assoc] at hd
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left p (K * p ^ e))).mp hd)
  have hne : b ^ (p ^ e) ≠ 1 := fun he => hpq (by simpa only [he, eval_one_cyclotomic_prime]
    using hqzero)
  have hpow : b ^ (p ^ (e + 1)) = 1 := by
    have he := cycl_relation p (b^(p ^ e))
    rw [hqzero, zero_mul, ← pow_mul, ← pow_succ] at he
    exact sub_eq_zero.mp he.symm
  have hb0 : b ≠ 0 := fun he => zero_ne_one (by simpa only [he, zero_pow (pow_pos hp.pos _).ne']
    using hpow)
  have ho := orderOf_eq_prime_pow hne hpow
  have hqd : p ^ (e + 1) ∣ q-1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hb0
  by_contra hc
  have hs : q ^ 2 ≤ N := Nat.minFac_sq_le_self hn₁.le hc
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hqd
  have hbound := Nat.pow_le_pow_left (show p ^ (e + 1) + 1 ≤ q by omega) 2
  nlinarith

private lemma power_residue_of_pow_one {N p t : ℕ} [Fact N.Prime] (ht : 0 < t)
    (hcard : N - 1 = p * t) {a : ZMod N} (ha : a ≠ 0) (h : a ^ t = 1) : ∃ x : ZMod N, x^p=a := by
  let u := Units.mk0 a ha
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod N)ˣ)
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
  change g ^ i = u at hi
  have ho : orderOf g = p * t := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : N.Prime), hcard]
  have hd : p * t ∣ i*t := by
    rw [← ho, orderOf_dvd_iff_pow_eq_one, pow_mul, hi]
    exact Units.ext (by simpa [u] using h)
  obtain ⟨j, hj⟩ := (Nat.mul_dvd_mul_iff_right ht).mp hd
  refine ⟨(g : ZMod N)^j, ?_⟩
  rw [← pow_mul, mul_comm j p, ← hj]
  simpa only [Units.val_pow_eq_pow_val, u, Units.val_mk0] using congrArg Units.val hi

/-- **Cyclotomic generalized Proth test.** For $N=Kp^{e+1}+1$, with $p$ prime and
$0<K<p^{e+1}$, the condition $\Phi_p(a^{Kp ^ e})=0$ modulo $N$ is equivalent to $N$ being
prime and $a$ not being a $p$th power modulo $N$. Here $Kp ^ e=(N-1)/p$.

Source: J. M. Grau and A. M. Oller-Marcén, [*A primality test for $Kp^n+1$ numbers*](https://arxiv.org/pdf/1011.4836v3), §2, Theorem 6, p. 3.
The source assumes $\gcd(K,p)=1$, and the version without it is derived here. -/
public theorem cyclotomic_proth_iff {N K p e : ℕ} (hp : p.Prime) (hK : 0 < K)
    (hsize : K < p ^ (e + 1)) (hn : N = K * p ^ (e + 1) + 1) (a : ZMod N) :
    (cyclotomic p (ZMod N)).eval (a ^ (K * p ^ e)) = 0 ↔
      N.Prime ∧ ¬ ∃ x : ZMod N, x ^ p = a := by
  have : Fact p.Prime := ⟨hp⟩
  let t := K * p ^ e
  have ht : 0 < t := Nat.mul_pos hK (pow_pos hp.pos _)
  have hcard : N-1 = p * t := by rw [hn, Nat.add_sub_cancel, pow_succ]; dsimp [t]; ring
  change (cyclotomic p (ZMod N)).eval (a ^ t) = 0 ↔ _
  constructor
  · intro h
    have hN := prime_of_vanishing hp hK hsize hn a h
    have : Fact N.Prime := ⟨hN⟩
    refine ⟨hN, ?_⟩
    rintro ⟨x, rfl⟩
    by_cases hx : x = 0
    · exact hp.ne_zero (by
        simpa [hx, zero_pow hp.ne_zero, zero_pow ht.ne', cyclotomic_prime] using h)
    · rw [← pow_mul, ← hcard, ZMod.pow_card_sub_one_eq_one hx, eval_one_cyclotomic_prime] at h
      have hle := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p N).mp h)
      have hp_le := Nat.le_of_dvd (Nat.sub_pos_of_lt hN.one_lt) (show p ∣ N-1 from ⟨t,hcard⟩)
      omega
  · rintro ⟨hN, hnres⟩
    have : Fact N.Prime := ⟨hN⟩
    have ha : a ≠ 0 := fun he => hnres ⟨0, by simp [he, zero_pow hp.ne_zero]⟩
    have hne : a ^ t ≠ 1 := fun he => hnres (power_residue_of_pow_one ht hcard ha he)
    have he := cycl_relation p (a ^ t)
    rw [← pow_mul, mul_comm t p, ← hcard, ZMod.pow_card_sub_one_eq_one ha, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)

end NumberTheory
