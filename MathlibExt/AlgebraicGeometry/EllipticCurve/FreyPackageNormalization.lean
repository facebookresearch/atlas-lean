/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_FreyPackage_of_counterexample.lean` and
`P2M/Sol/S_FreyPackage_of_counterexample.lean`
(Anthropic, `anthropics/fermats-last-theorem` at `6e837e75355538c7f80bab5b956861e86c4eacc2`):
Copyright (c) 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0:
https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/LICENSE
Authors: Anthropic (project attribution in `formalization.yaml`).
Adapted portion: the statement and proof of `FreyPackage.of_counterexample`.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FreyCurve

import Mathlib.Data.Int.GCD

/-!
# Normalizing a prime-exponent Fermat solution

Given nonzero integers $a,b,c$ with $a^p+b^p=c^p$ for a natural prime $p\ge5$,
we divide out the common gcd, use the odd exponent to put an even term second,
and choose the sign of the first term so it is $3$ modulo $4$. This gives a `FreyPackage`.

## References

* Anthropic, *Fermat's Last Theorem in Lean 4*, `FreyPackage.of_counterexample`,
  [statement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_of_counterexample.lean)
  and [proof](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FreyPackage_of_counterexample.lean).
* [Imperial College London FLT project](https://github.com/ImperialCollegeLondon/FLT),
  blueprint §§2.5–2.6, for the normalized package and its curve model.
-/

/-- **Normalizing a prime-exponent Fermat solution.** Suppose $a,b,c$ are nonzero integers,
$p$ is a natural prime with $p\ge5$, and $a^p+b^p=c^p$. Then a Frey package exists: a tuple
of nonzero integers $a',b',c'$ satisfying the Fermat equation at a prime exponent at least five,
with $\gcd(a',b')=1$, $a'\equiv3\pmod4$, and $b'\equiv0\pmod2$. The conclusion is existence
of a package, without an explicit equality identifying its exponent with $p$.

Sources: the Frey–Serre proof strategy and the [Imperial College London Fermat project](https://github.com/ImperialCollegeLondon/FLT) for the normalized package and curve model; Anthropic's [Frey package normalization statement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_of_counterexample.lean). -/
public theorem FreyPackage.exists_of_fermat_counterexample (a b c : ℤ) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : a ^ p + b ^ p = c ^ p) : Nonempty FreyPackage := by
  have hpOdd := hp.odd_of_ne_two (by omega)
  -- Divide all three entries by the positive gcd of the first two.
  obtain ⟨a, b, c, ha, hb, hc, hab, h⟩ :
      ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ Int.gcd a b = 1 ∧ a ^ p + b ^ p = c ^ p := by
    obtain ⟨d, a', b', hd, hab, ha', hb'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left b ha)
    have hscaled : (d : ℤ) ^ p * (a' ^ p + b' ^ p) = c ^ p := by
      rw [mul_comm, add_mul, ← mul_pow, ← mul_pow, ← ha', ← hb', h]
    obtain ⟨c', hc'⟩ := (Int.pow_dvd_pow_iff hp.ne_zero).mp ⟨_, hscaled.symm⟩
    rw [hc', mul_pow] at hscaled
    have hd0 : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    exact ⟨a', b', c', left_ne_zero_of_mul (ha' ▸ ha), left_ne_zero_of_mul (hb' ▸ hb),
      right_ne_zero_of_mul (hc' ▸ hc), hab, mul_left_cancel₀ (pow_ne_zero _ hd0) hscaled⟩
  -- Put the even entry second, moving the right-hand term across if necessary.
  obtain ⟨a, b, c, ha, hb, hc, hab, hbEven, h⟩ :
      ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ Int.gcd a b = 1 ∧ Even b ∧ a ^ p + b ^ p = c ^ p := by
    by_cases hbEven : Even b
    · exact ⟨a, b, c, ha, hb, hc, hab, hbEven, h⟩
    by_cases haEven : Even a
    · exact ⟨b, a, c, hb, ha, hc, (Int.gcd_comm b a).trans hab, haEven, by rwa [add_comm]⟩
    have hcEven : Even c := by
      have hcp : Even (c ^ p) := by
        rw [← h]
        exact ((Int.not_even_iff_odd.mp haEven).pow).add_odd ((Int.not_even_iff_odd.mp hbEven).pow)
      exact (Int.even_pow.mp hcp).1
    refine ⟨a, -c, -b, ha, neg_ne_zero.mpr hc, neg_ne_zero.mpr hb, ?_, hcEven.neg, ?_⟩
    · -- Any common divisor of `a` and `c` also divides `b`.
      rw [Int.gcd_neg]
      have hga := Int.gcd_dvd_left a c
      have hgc := Int.gcd_dvd_right a c
      have hgb : (Int.gcd a c : ℤ) ∣ b := (Int.pow_dvd_pow_iff hp.ne_zero).mp <| by
        rw [eq_sub_of_add_eq' h]
        exact dvd_sub (pow_dvd_pow_of_dvd hgc p) (pow_dvd_pow_of_dvd hga p)
      exact Nat.dvd_one.mp (hab ▸ Int.dvd_gcd hga hgb)
    · simp only [hpOdd.neg_pow]
      omega
  -- Coprimality forces the first entry to be odd. Negate the triple if it is `1` modulo `4`.
  have haOdd : Odd a := Int.not_even_iff_odd.mp fun haEven => by
    have hd : 2 ∣ Int.gcd a b :=
      Int.dvd_gcd (even_iff_two_dvd.mp haEven) (even_iff_two_dvd.mp hbEven)
    simp [hab] at hd
  have haMod2 := Int.odd_iff.mp haOdd
  obtain ⟨a, b, c, ha, hb, hc, hab, haMod4, hbEven, h⟩ :
      ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ Int.gcd a b = 1 ∧ a % 4 = 3 ∧ Even b ∧
        a ^ p + b ^ p = c ^ p := by
    rcases (show a % 4 = 1 ∨ a % 4 = 3 by omega) with ha1 | ha3
    · refine ⟨-a, -b, -c, neg_ne_zero.mpr ha, neg_ne_zero.mpr hb, neg_ne_zero.mpr hc,
        by simpa only [Int.neg_gcd, Int.gcd_neg] using hab, by omega, hbEven.neg, ?_⟩
      simpa only [hpOdd.neg_pow, neg_add] using congrArg Neg.neg h
    · exact ⟨a, b, c, ha, hb, hc, hab, ha3, hbEven, h⟩
  exact ⟨{
    a, b, c, ha0 := ha, hb0 := hb, hc0 := hc, p, pp := hp, hp5, hFLT := h
    hgcdab := by simp [gcd, hab]
    ha4 := (ZMod.intCast_eq_intCast_iff' a 3 4).mpr haMod4
    hb2 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mpr (even_iff_two_dvd.mp hbEven)
  }⟩
