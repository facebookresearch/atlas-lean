/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits

/-!
# Binary Riesel repintegers of 18107

Repeating the binary digits of 18107 a natural number of times congruent to 31 modulo 56
produces an odd number. Its residue modulo 11184810 gives a proper divisor of `k * 2 ^ n - 1`
for each positive exponent `n`, by checking the 24 exponent classes.

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes,
  Leif Schaumann and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*,
  INTEGERS 26 (2026), Article A12, pp. 1–13, Section 2 and Theorems 3.5–3.6.
  https://math.colgate.edu/~integers/aa12/aa12.pdf
* The residue argument follows `isSierpinskiNumber_repstring_18107` in
  `MathlibExt.NumberTheory.SierpinskiRepinteger18107`; the covering check follows
  `isRieselNumber_repstring_101` in `MathlibExt.NumberTheory.RieselRepdigit101`.
-/

namespace MetaMathlibExt

private theorem rieselRepinteger18107_modEq {t : ℕ} (ht : t ≡ 31 [MOD 56]) :
    repstring 2 18107 0 t ≡ 10702091 [MOD 11184810] := by
  -- Include the denominator in the modulus to pass through natural-number division.
  have hstep : 32768 ^ 31 * 32768 ^ 56 ≡ 32768 ^ 31 [MOD 32767 * 11184810] := by
    decide +kernel
  have hcycle (q : ℕ) : 32768 ^ (31 + 56 * q) ≡ 32768 ^ 31 [MOD 32767 * 11184810] := by
    induction q with
    | zero => simp only [Nat.mul_zero, Nat.add_zero, Nat.ModEq.refl]
    | succ q ih =>
      rw [Nat.mul_succ 56 q, ← Nat.add_assoc, pow_add]
      exact (ih.mul_right _).trans hstep
  have hpow : 32768 ^ t ≡ 32768 ^ 31 [MOD 32767 * 11184810] := by
    simpa only [← show t % 56 = 31 from ht, Nat.mod_add_div] using hcycle (t / 56)
  have hnum := (hpow.sub_right (Nat.one_le_pow _ _ (by decide))
    (Nat.one_le_pow _ _ (by decide))).mul_left 18107
  have hdigits : (Nat.digits 2 18107).length = 15 := by decide +kernel
  change 18107 * (2 ^ ((0 + (Nat.digits 2 18107).length) * t) - 1) /
    (2 ^ (0 + (Nat.digits 2 18107).length) - 1) % 11184810 = _
  rw [hdigits, zero_add, pow_mul (2 : ℕ) 15 t]
  change 18107 * (32768 ^ t - 1) / 32767 % 11184810 = _
  rw [← Nat.mod_mul_right_div_self]
  exact (congrArg (· / 32767) hnum).trans (by decide +kernel)

/-- **Binary repintegers of 18107 that are Riesel numbers.** For every natural number
$t \equiv 31 \pmod{56}$, the binary repinteger $18107_2^{(t)} = 18107\,(2^{15t} - 1)/(2^{15} - 1)$,
whose binary expansion is that of $18107$ (fifteen binary digits) written $t$ times, is a Riesel
number.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 3.6
(`integers-2026-A12-thm-3-6`). -/
public theorem isRieselNumber_repstring_18107 {t : ℕ} (ht : t ≡ 31 [MOD 56]) :
    IsRieselNumber (repstring 2 18107 0 t) := by
  let k := repstring 2 18107 0 t
  have hk : k ≡ 10702091 [MOD 11184810] := rieselRepinteger18107_modEq ht
  refine ⟨Nat.odd_iff.mpr (hk.of_dvd (by decide : 2 ∣ 11184810)), ?_⟩
  intro n _
  change ¬ (k * 2 ^ n - 1).Prime
  have hcover : ∀ r : Fin 24, ∃ p ∈ [3, 7, 5, 17, 13, 241],
      2 ≤ p ∧ p ≤ 241 ∧ p ∣ 11184810 ∧ 2 ^ 24 ≡ 1 [MOD p] ∧
      10702091 * 2 ^ (r : ℕ) ≡ 1 [MOD p] := by decide +kernel
  obtain ⟨p, _, hp, hp_le, hmod, hperiod, hr⟩ := hcover ⟨n % 24, Nat.mod_lt _ (by decide)⟩
  have hpow : 2 ^ n ≡ 2 ^ (n % 24) [MOD p] := by
    calc
      2 ^ n = 2 ^ (n % 24) * (2 ^ 24) ^ (n / 24) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2 ^ (n % 24) [MOD p] := by
        simpa only [one_pow, mul_one] using (hperiod.pow (n / 24)).mul_left (2 ^ (n % 24))
  have hfactor : p ∣ k * 2 ^ n - 1 := (((hk.of_dvd hmod).mul hpow).trans hr).symm.dvd'
  have hk_le : 10702091 ≤ k := calc
    10702091 = k % 11184810 := hk.symm
    _ ≤ k := Nat.mod_le _ _
  have hle : k ≤ k * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  exact Nat.not_prime_of_dvd_of_lt hfactor hp (by omega)

end MetaMathlibExt
