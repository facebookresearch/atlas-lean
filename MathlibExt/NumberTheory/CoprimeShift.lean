/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Shifting an integer into the units modulo d

If `gcd(x, d, z) = 1` with `d ≠ 0`, then some `x + t z` with `t : ℤ` is coprime to `d`. Taking
`t` by the Chinese remainder theorem, `t ≡ 1` modulo the primes of `d` dividing `x` and `t ≡ 0`
modulo the others, works.

## Main results

* `exists_int_coprime_add_mul_of_gcd_eq_one`
-/

@[expose] public section

/-- If `d ≠ 0` and `gcd (gcd |x| d) |z| = 1`, then there is `t : ℤ` with `|x + t z|` coprime to
`d`. -/
theorem exists_int_coprime_add_mul_of_gcd_eq_one (x z : ℤ) (d : ℕ) (hd : d ≠ 0)
    (hcop : Nat.gcd (Nat.gcd x.natAbs d) z.natAbs = 1) :
    ∃ t : ℤ, Nat.Coprime (x + t * z).natAbs d := by
  let s := d.primeFactors
  let sx := s.filter (fun p ↦ p ∣ x.natAbs)
  let a := ∏ p ∈ sx, p
  let b := ∏ p ∈ s \ sx, p
  have hab : a.Coprime b := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (by
      exact (Finset.mem_filter.mp hp).1)
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    rw [Nat.coprime_primes hpprime hqprime]
    intro hpq
    subst q
    exact (Finset.mem_sdiff.mp hq).2 hp
  let t : ℕ := Nat.chineseRemainder hab 1 0
  refine ⟨(t : ℤ), ?_⟩
  by_contra hn
  obtain ⟨p, hpprime, hpX, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hps : p ∈ s := hpprime.mem_primeFactors hpd hd
  by_cases hpx : p ∣ x.natAbs
  · have hpsx : p ∈ sx := Finset.mem_filter.mpr ⟨hps, hpx⟩
    have hpa : p ∣ a := Finset.dvd_prod_of_mem id hpsx
    have ht1 : t ≡ 1 [MOD p] := (Nat.chineseRemainder hab 1 0).property.1.of_dvd hpa
    have hsum : (p : ℤ) ∣ x + (t : ℤ) * z := Int.natCast_dvd.mpr hpX
    have hx : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
    have htz : (p : ℤ) ∣ (t : ℤ) * z := (dvd_add_right hx).mp hsum
    have htmod : (t : ℤ) ≡ 1 [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr ht1
    have htzmod : (t : ℤ) * z ≡ z [ZMOD (p : ℤ)] := by
      simpa using htmod.mul (Int.ModEq.refl z)
    have htz0 : (t : ℤ) * z ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr htz
    have hzint : (p : ℤ) ∣ z :=
      Int.modEq_zero_iff_dvd.mp (htzmod.symm.trans htz0)
    have hpz : p ∣ z.natAbs := Int.natCast_dvd.mp hzint
    have hpg : p ∣ Nat.gcd (Nat.gcd x.natAbs d) z.natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd hpx hpd) hpz
    rw [hcop] at hpg
    exact hpprime.not_dvd_one hpg
  · have hpsx : p ∉ sx := by simp [sx, hpx]
    have hpb : p ∣ b := Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hps, hpsx⟩)
    have ht0 : t ≡ 0 [MOD p] := (Nat.chineseRemainder hab 1 0).property.2.of_dvd hpb
    have hpt : p ∣ t := Nat.modEq_zero_iff_dvd.mp ht0
    have hsum : (p : ℤ) ∣ x + (t : ℤ) * z := Int.natCast_dvd.mpr hpX
    have htint : (p : ℤ) ∣ (t : ℤ) := by exact_mod_cast hpt
    have hterm : (p : ℤ) ∣ (t : ℤ) * z := dvd_mul_of_dvd_left htint z
    have hxint : (p : ℤ) ∣ x := (dvd_add_left hterm).mp hsum
    exact hpx (Int.natCast_dvd.mp hxint)
