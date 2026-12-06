/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Montgomery reduction

For a modulus `m ≥ 1` and an auxiliary modulus `R ≥ 1` coprime to `m`, Montgomery reduction
computes `T R⁻¹ mod m` for `0 ≤ T < m R` without dividing by `m`: with `m' = -m⁻¹ mod R` and
`U = T m' mod R`, the sum `T + U m` is divisible by `R`, and the exact quotient `(T + U m) / R` is
congruent to `T R⁻¹` modulo `m` and lies in `[0, 2 m)`, so it is `T R⁻¹ mod m` or that plus `m`.
When `R = bⁿ` with `n ≥ 1`, `R` is coprime to `m` exactly when `b` is, and for a radix `b ≥ 2`,
reduction modulo `R` and division by `R` keep and drop the `n` least significant base-`b` digits.

All quantities are natural numbers, and `/` and `%` on them are floor division and remainder.
The inverses `m⁻¹` modulo `R` and `R⁻¹` modulo `m` are the inverses in `ZMod R` and `ZMod m`, and
the residue `x mod n` of an element `x` of `ZMod n` is its representative `x.val` in `[0, n)`.

## Main statements

* `Cslib.Algorithms.Lean.MontgomeryReduction.reduction_spec`: the quotient `(T + U m) / R` is
  exact, congruent to `T R⁻¹` modulo `m`, and below `2 m`; and for `R = bⁿ`, coprimality with `R`
  is coprimality with `b`, and reduction modulo `R` and division by `R` act on base-`b` digits.

## References

* Alfred J. Menezes, Paul C. van Oorschot and Scott A. Vanstone, *Handbook of Applied
  Cryptography*, CRC Press (1996), Chapter 14, §14.3.2: the choice `R = bⁿ` discussed before
  Fact 14.29, Fact 14.29 with its justification, and Note 14.30.
* Peter L. Montgomery, *Modular multiplication without trial division*, Mathematics of
  Computation 44 (1985), 519–521, where the method originates.
-/

set_option autoImplicit false

public section

namespace Cslib.Algorithms.Lean.MontgomeryReduction

/- The clauses that assume `gcd(m, R) = 1`, following HAC's justification of Fact 14.29 and
Note 14.30(i). -/
private theorem coprime_clauses {m R m' T U : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R)
    (hmR : Nat.Coprime m R) (hm' : m' = (-(m : ZMod R)⁻¹).val) (hT : T < m * R)
    (hU : U = T * m' % R) :
    (R ∣ m * m' + 1 ∧ m' < R) ∧ U < R ∧ R ∣ T + U * m ∧
      (((T + U * m) / R : ℕ) : ZMod m) = (T : ZMod m) * (R : ZMod m)⁻¹ ∧
      (T + U * m) / R < 2 * m ∧
      ((T + U * m) / R = ((T : ZMod m) * (R : ZMod m)⁻¹).val ∨
        (T + U * m) / R = ((T : ZMod m) * (R : ZMod m)⁻¹).val + m) := by
  have : NeZero R := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  -- `m m' ≡ -1 (mod R)`.
  have hmm' : ((m * m' + 1 : ℕ) : ZMod R) = 0 := by
    have hm'R : (m' : ZMod R) = -(m : ZMod R)⁻¹ := by rw [hm', ZMod.natCast_zmod_val]
    push_cast
    rw [hm'R, mul_neg, ZMod.coe_mul_inv_eq_one m hmR, neg_add_cancel]
  have hUR : U < R := hU ▸ Nat.mod_lt _ (by omega)
  -- `T + U m ≡ T (1 + m m') ≡ 0 (mod R)`.
  have hdiv : R ∣ T + U * m := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hsum : ((T + U * m : ℕ) : ZMod R) = (T : ZMod R) * ((m * m' + 1 : ℕ) : ZMod R) := by
      simp only [hU, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_mod]
      ring
    rw [hsum, hmm', mul_zero]
  set q := (T + U * m) / R with hq
  -- `R q = T + U m ≡ T (mod m)`, so `q ≡ T R⁻¹ (mod m)`.
  have hcong : (q : ZMod m) = (T : ZMod m) * (R : ZMod m)⁻¹ := by
    have hRq : ((R * q : ℕ) : ZMod m) = ((T + U * m : ℕ) : ZMod m) := by
      rw [Nat.mul_div_cancel' hdiv]
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, mul_zero, add_zero] at hRq
    calc (q : ZMod m) = (R : ZMod m) * (R : ZMod m)⁻¹ * q := by
          rw [ZMod.coe_mul_inv_eq_one R hmR.symm, one_mul]
      _ = (R : ZMod m) * q * (R : ZMod m)⁻¹ := by ring
      _ = (T : ZMod m) * (R : ZMod m)⁻¹ := by rw [hRq]
  -- `T + U m < m R + R m`, so `q < 2 m`.
  have hlt : q < 2 * m := by
    rw [hq, Nat.div_lt_iff_lt_mul (by omega)]
    have hUm : U * m < R * m := Nat.mul_lt_mul_of_pos_right hUR (by omega)
    linarith
  -- `q ≡ T R⁻¹ mod m (mod m)` and `q < 2 m`.
  set r := ((T : ZMod m) * (R : ZMod m)⁻¹).val with hr
  have hrm : r < m := ZMod.val_lt _
  have hmod : q % m = r := by
    have hqr : (q : ZMod m) = (r : ZMod m) := by rw [hr, ZMod.natCast_zmod_val, hcong]
    rw [ZMod.natCast_eq_natCast_iff'] at hqr
    rw [hqr, Nat.mod_eq_of_lt hrm]
  have hsplit := Nat.div_add_mod q m
  have hqm : q / m < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
  refine ⟨⟨(ZMod.natCast_eq_zero_iff _ _).1 hmm', hm' ▸ ZMod.val_lt _⟩, hUR, hdiv, hcong, hlt,
    ?_⟩
  obtain h | h : q / m = 0 ∨ q / m = 1 := by
    generalize q / m = d at hqm
    omega
  · rw [h, hmod, Nat.mul_zero, Nat.zero_add] at hsplit
    exact Or.inl hsplit.symm
  · rw [h, hmod, Nat.mul_one] at hsplit
    exact Or.inr (by omega)

/-- **Montgomery reduction.** Let $m \ge 1$ and $R \ge 1$ be natural numbers.

* Suppose $\gcd(m, R) = 1$. Let $m' = -m^{-1} \bmod R$, the representative in $[0, R)$ of
  $-m^{-1}$, where $m^{-1}$ is the inverse of $m$ in `ZMod R`; let $T$ be a natural number with
  $T < mR$; and put $U = Tm' \bmod R$. Then:
  1. $R \mid mm' + 1$, that is $mm' \equiv -1 \pmod R$, and $m' < R$ and $U < R$;
  2. $R \mid T + Um$, so the natural-number quotient $(T + Um)/R$ is exact;
  3. $(T + Um)/R \equiv TR^{-1} \pmod m$, as an equality in `ZMod m`, where $R^{-1}$ is the
     inverse of $R$ there;
  4. $(T + Um)/R < 2m$, and $(T + Um)/R$ equals either $TR^{-1} \bmod m$ or
     $(TR^{-1} \bmod m) + m$, where $TR^{-1} \bmod m$ is the representative in $[0, m)$ of
     $TR^{-1}$ in `ZMod m`.
* Suppose $R = b^n$ for natural numbers $b$ and $n \ge 1$. Then $\gcd(m, R) = 1$ if and only if
  $\gcd(m, b) = 1$; if moreover $b = 2^k$ with $k \ge 1$, then $\gcd(m, R) = 1$ if and only if
  $m$ is odd; and if $b \ge 2$, reduction modulo $R$ keeps the $n$ least significant base-$b$
  digits and division by $R$ drops them: for every natural number $x$,
  `x % R = Nat.ofDigits b ((Nat.digits b x).take n)` and
  `x / R = Nat.ofDigits b ((Nat.digits b x).drop n)`, where `Nat.digits b x` lists the base-$b$
  digits of $x$ from the least significant and `Nat.ofDigits b` reads such a list back as a
  number.

Source: Menezes, van Oorschot and Vanstone, *Handbook of Applied Cryptography* (1996), §14.3.2:
the choice $R = b^n$ discussed before Fact 14.29, Fact 14.29 with its justification, and
Note 14.30(i)–(ii). The method is due to Montgomery, *Modular multiplication without trial
division*, Mathematics of Computation 44 (1985). -/
theorem reduction_spec (m R : ℕ) (hm : 1 ≤ m) (hR : 1 ≤ R) :
    (Nat.Coprime m R → ∀ m' T U : ℕ, m' = (-(m : ZMod R)⁻¹).val → T < m * R →
      U = T * m' % R →
        (R ∣ m * m' + 1 ∧ m' < R) ∧ U < R ∧ R ∣ T + U * m ∧
        (((T + U * m) / R : ℕ) : ZMod m) = (T : ZMod m) * (R : ZMod m)⁻¹ ∧
        (T + U * m) / R < 2 * m ∧
        ((T + U * m) / R = ((T : ZMod m) * (R : ZMod m)⁻¹).val ∨
          (T + U * m) / R = ((T : ZMod m) * (R : ZMod m)⁻¹).val + m)) ∧
    ∀ b n : ℕ, 1 ≤ n → R = b ^ n →
      (Nat.Coprime m R ↔ Nat.Coprime m b) ∧
      (∀ k : ℕ, 1 ≤ k → b = 2 ^ k → (Nat.Coprime m R ↔ Odd m)) ∧
      (2 ≤ b → ∀ x : ℕ, x % R = Nat.ofDigits b ((b.digits x).take n) ∧
        x / R = Nat.ofDigits b ((b.digits x).drop n)) := by
  refine ⟨fun hmR m' T U hm' hT hU => coprime_clauses hm hR hmR hm' hT hU, ?_⟩
  intro b n hn hRb
  subst hRb
  refine ⟨Nat.coprime_pow_right_iff hn m b, ?_, ?_⟩
  · intro k hk hbk
    subst hbk
    rw [Nat.coprime_pow_right_iff hn, Nat.coprime_pow_right_iff hk, Nat.coprime_two_right]
  · intro hb x
    exact ⟨Nat.self_mod_pow_eq_ofDigits_take n x hb, Nat.self_div_pow_eq_ofDigits_drop n x hb⟩

end Cslib.Algorithms.Lean.MontgomeryReduction
