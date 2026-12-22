/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Localization.AtTwoArithmetic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.NatInt

/-!
# Torsion modules over two-local integers

Let `A` be a localization of the integers at `(2)`. An `A`-module is
torsion exactly when each element is annihilated by a power of two.
The exponent may depend on the element. A regular annihilating scalar
has an integer numerator, which factors into a power of two and an
odd factor. The odd factor is a unit in `A` and can be cancelled.

The scalar, natural-number and integer formulations below retain the
same annihilation maps, by the canonical scalar-cast identities.
-/

@[expose] public section

open IsLocalization.TwoLocal

universe uA uM

namespace Module.TwoLocal

variable {A : Type uA} [CommRing A] [Algebra ℤ A]
  [IsLocalization.AtPrime A primeTwo]
  {M : Type uM} [AddCommGroup M] [Module A M]

/-- Over two-local integers, torsion is elementwise annihilation by powers of two. -/
theorem isTorsion_iff_two_power_smul :
    Module.IsTorsion A M ↔ ∀ m : M, ∃ n : ℕ, (2 : A) ^ n • m = 0 := by
  letI : IsDomain A := IsLocalization.isDomain_of_atPrime A primeTwo
  constructor
  · intro h m
    obtain ⟨r, hr⟩ := @h m
    have hr0 : (r : A) ≠ 0 := nonZeroDivisors.ne_zero r.property
    obtain ⟨⟨z, s⟩, hs⟩ := IsLocalization.surj primeTwo.primeCompl (r : A)
    have hsUnit : IsUnit (algebraMap ℤ A (s : ℤ)) := IsLocalization.map_units A s
    have hz0 : z ≠ 0 := by
      intro hz
      have hz' : (r : A) * algebraMap ℤ A (s : ℤ) = 0 := by simpa [hz] using hs
      exact (mul_ne_zero hr0 hsUnit.ne_zero) hz'
    obtain ⟨n, b, hz, hb⟩ := exists_eq_two_pow_mul_not_two_dvd hz0
    have hnum : algebraMap ℤ A z • m = 0 := by
      rw [← hs, mul_comm, mul_smul, hr, smul_zero]
    have hpower : ((2 : A) ^ n * algebraMap ℤ A b) • m = 0 := by
      simpa only [hz, map_mul, map_pow, map_ofNat] using hnum
    rw [mul_smul, smul_comm] at hpower
    refine ⟨n, ?_⟩
    exact ((isUnit_algebraMap_iff_not_two_dvd A b).2 hb).smul_left_cancel.mp
      (by simpa only [smul_zero] using hpower)
  · intro h m
    obtain ⟨n, hn⟩ := h m
    exact ⟨⟨(2 : A) ^ n, two_pow_mem_nonZeroDivisors A n⟩, hn⟩

/-- Casting a natural power of two gives the same repeated-addition annihilator. -/
theorem two_power_smul_eq_nsmul (n : ℕ) (m : M) :
    (2 : A) ^ n • m = (2 ^ n : ℕ) • m := by
  have h : (2 : A) ^ n = ((2 ^ n : ℕ) : A) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [h, Nat.cast_smul_eq_nsmul]

/-- The additive-group formulation of two-local torsion uses the same powers of two. -/
theorem isTorsion_iff_two_power_nsmul :
    Module.IsTorsion A M ↔ ∀ m : M, ∃ n : ℕ, (2 ^ n : ℕ) • m = 0 := by
  simpa only [two_power_smul_eq_nsmul] using (isTorsion_iff_two_power_smul (A := A) (M := M))

/-- Integer powers give the same annihilation map as the two-local scalar powers. -/
theorem two_power_smul_eq_zsmul (n : ℕ) (m : M) :
    (2 : A) ^ n • m = (2 ^ n : ℤ) • m := by
  have h : (2 : A) ^ n = ((2 ^ n : ℤ) : A) := by
    simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_ofNat]
  rw [h, Int.cast_smul_eq_zsmul]

/-- Torsion over two-local integers is precisely elementwise integer two-primary torsion. -/
theorem isTorsion_iff_two_power_zsmul :
    Module.IsTorsion A M ↔ ∀ m : M, ∃ n : ℕ, (2 ^ n : ℤ) • m = 0 := by
  simpa only [two_power_smul_eq_zsmul] using (isTorsion_iff_two_power_smul (A := A) (M := M))

end Module.TwoLocal
