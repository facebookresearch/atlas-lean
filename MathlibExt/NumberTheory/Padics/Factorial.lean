/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from `ZInQKernel/Contrib/OneProof/PanBergerFontaine.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source file at commit
`e9956cda4174c060ff85f5a6ddc7e4003e63fdd3`.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Powers of `p` dividing factorials, and `pⁿ/n! ∈ ℤ_[p]`

For natural numbers `p > 0` and `k`, `p ^ k` divides `(p k)!` (`Nat.pow_dvd_factorial_mul`):
`(p (k + 1))!` is divisible by `(p k)! · p!`, and `p ∣ p!`. For a prime `p` and `n : ℕ`, `pⁿ/n!`
is a `p`-adic integer (`PadicInt.exists_mul_factorial_eq_pow`), since the multiplicity of `p` in
`n!` is at most `n` (`multiplicity_factorial_le`).

These bounds make the divided powers `xⁿ/n!` of multiples `x` of `p` integral, as in Fontaine's
crystalline period ring (`MathlibExt.RingTheory.Perfectoid.CrystallinePeriodRingGalois`).
-/

public section

namespace Nat

/-- For natural numbers `p` and `k` with `0 < p`, `p ^ k` divides `(p k)!`. -/
theorem pow_dvd_factorial_mul {p : ℕ} (hp : 0 < p) (k : ℕ) : p ^ k ∣ (p * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one]
    exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hp le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

end Nat

namespace PadicInt

variable (p : ℕ) [hp : Fact p.Prime]

/-- If `n! = p^v m` with `p ∤ m`, then `v ≤ n`: `v` is the multiplicity of `p` in `n!`, which is
at most `n` (`multiplicity_factorial_le`). -/
private theorem le_of_factorial_eq_pow_mul {n v m : ℕ} (hpm : ¬p ∣ m)
    (h : n.factorial = p ^ v * m) : v ≤ n := by
  have hv : multiplicity p n.factorial = v := by
    refine multiplicity_eq_of_dvd_of_not_dvd ⟨m, h⟩ fun hd => hpm ?_
    rw [h, pow_succ] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos v) hd
  exact hv ▸ multiplicity_factorial_le p n

/-- For a prime `p` and `n : ℕ`, `pⁿ/n! ∈ ℤ_[p]`: there is `e ∈ ℤ_[p]` with `e · n! = pⁿ` in
`ℚ_[p]`. -/
theorem exists_mul_factorial_eq_pow (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) * (n.factorial : ℚ_[p]) = (p : ℚ_[p]) ^ n := by
  obtain ⟨v, m, hpm, hvm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero n) p hp.out.ne_one
  have hu : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpm))
  have hv : v ≤ n := le_of_factorial_eq_pow_mul p hpm hvm
  refine ⟨(p : ℤ_[p]) ^ (n - v) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_⟩
  have hum : (((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (m : ℚ_[p]) = 1 := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hu.val_inv_mul
    rwa [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one] at this
  rw [hvm]
  push_cast
  calc ((p : ℚ_[p]) ^ (n - v) * (((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) *
        ((p : ℚ_[p]) ^ v * (m : ℚ_[p]))
      = (p : ℚ_[p]) ^ (n - v) * (p : ℚ_[p]) ^ v *
          ((((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (m : ℚ_[p])) := by ring
    _ = (p : ℚ_[p]) ^ n := by rw [hum, mul_one, ← pow_add, Nat.sub_add_cancel hv]

end PadicInt
