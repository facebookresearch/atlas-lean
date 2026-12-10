/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Exact period of the self - powers modulo a prime

## References

* A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 4, part 2](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset4-2sol/),
  MIT OpenCourseWare, Spring 2012, problem 5, p. 2.
-/

namespace ZMod

/-- **Least period of self-powers modulo a prime.** For positive indices the sequence $n^n$
modulo a prime $p$ has period $h$ exactly when $p(p-1)$ divides $h$. In particular its least
positive period is $p(p-1)$.

Source: A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 4, part 2](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset4-2sol/),
MIT OCW, Spring 2012, problem 5, p. 2. -/
public theorem self_pow_period_iff {p : ℕ} (hp : p.Prime) (h : ℕ) :
    (∀ n : ℕ, 0 < n → ((n + h : ℕ) : ZMod p) ^ (n + h) = (n : ZMod p) ^ n) ↔ p * (p - 1) ∣ h := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro per
    have e := per p hp.pos
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, zero_pow hp.ne_zero] at e
    have h₀ : (h : ZMod p) = 0 := by by_contra hh; exact pow_ne_zero _ hh e
    have hpd := (ZMod.natCast_eq_zero_iff h p).mp h₀
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    let r := (g : ZMod p).val
    have hr : 0 < r := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr g.ne_zero)
    have eq := per r hr
    rw [Nat.cast_add, h₀, add_zero, pow_add, ZMod.natCast_zmod_val] at eq
    have pow1 : (g : ZMod p) ^ h = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero r g.ne_zero); simpa only [mul_one] using eq
    have hd := orderOf_dvd_of_pow_eq_one pow1
    rw [orderOf_units, hg] at hd
    have cop := (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right _)
    exact cop.mul_dvd_of_dvd_of_dvd hpd hd
  · rintro ⟨k, rfl⟩ n hn
    have h₀ : ((p * (p - 1) * k : ℕ) : ZMod p) = 0 := by push_cast; simp
    rw [Nat.cast_add, h₀, add_zero, pow_add]
    by_cases h : (n : ZMod p) = 0
    · simp [h, zero_pow hn.ne']
    · have e := ZMod.pow_card_sub_one_eq_one h
      rw [show p * (p - 1) * k = (p - 1) * (p * k) by ring, pow_mul, e, one_pow, mul_one]

end ZMod
