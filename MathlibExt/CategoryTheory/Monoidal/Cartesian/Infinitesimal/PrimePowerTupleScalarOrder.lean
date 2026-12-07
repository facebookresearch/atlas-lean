/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleLeastOrder

/-!
# Scalar powers and the orders of prime-power tuples

Multiplying every coordinate by `p^s` raises the common divisibility threshold by `s`,
truncated at the modulus exponent. The resulting tuple is realized at an order precisely
when that threshold times the defining word length reaches the modulus exponent.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {p n r : ℕ}

private theorem val_mul_primePow_dvd_iff (hp : p.Prime) (s : ℕ) {e : ℕ} (he : e ≤ n)
    (x : ZMod (p ^ n)) : p ^ e ∣ (((p : ZMod (p ^ n)) ^ s) * x).val ↔
      p ^ (e - s) ∣ x.val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  have hval : (((p : ZMod (p ^ n)) ^ s) * x).val = (p ^ s * x.val) % p ^ n := by
    rw [← ZMod.val_natCast (p ^ n) (p ^ s * x.val), Nat.cast_mul, Nat.cast_pow,
      ZMod.natCast_zmod_val]
  rw [hval, Nat.dvd_mod_iff (pow_dvd_pow p he)]
  by_cases h : e ≤ s
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact ⟨fun _ ↦ one_dvd _, fun _ ↦ (pow_dvd_pow p h).trans (dvd_mul_right _ _)⟩
  · have hpow : p ^ e = p ^ s * p ^ (e - s) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_not_ge h)]
    rw [hpow, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos s)]

/-- Multiplication of every coordinate by `p^s` adds `s` to the common threshold,
with truncation at the modulus exponent. -/
theorem commonPrimePowerThreshold_mul_pow (hp : p.Prime) (s : ℕ)
    (a : Fin r → ZMod (p ^ n)) :
    commonPrimePowerThreshold (fun i ↦ (p : ZMod (p ^ n)) ^ s * a i) =
      min n (s + commonPrimePowerThreshold a) := by
  let b : Fin r → ZMod (p ^ n) := fun i ↦ (p : ZMod (p ^ n)) ^ s * a i
  let t := commonPrimePowerThreshold a
  have h (e : ℕ) (he : e ≤ n) : e ≤ commonPrimePowerThreshold b ↔ e ≤ s + t := by
    rw [← commonPrimePowerThreshold_dvd_iff b he]
    change (∀ i, p ^ e ∣ (((p : ZMod (p ^ n)) ^ s) * a i).val) ↔ _
    simp only [val_mul_primePow_dvd_iff hp s he]
    rw [commonPrimePowerThreshold_dvd_iff a (le_trans (Nat.sub_le e s) he)]
    omega
  have hb : commonPrimePowerThreshold b ≤ n := Nat.findGreatest_le n
  have hmin : min n (s + t) ≤ n := min_le_left _ _
  exact le_antisymm (le_min hb ((h _ hb).mp le_rfl)) ((h _ hmin).mpr (min_le_right _ _))

/-- Scaling kills every coordinate exactly at saturation. This includes zero tuples
and empty arity, whose common threshold is already the modulus exponent. -/
theorem mul_pow_tuple_eq_zero_iff (hp : p.Prime) (s : ℕ) (a : Fin r → ZMod (p ^ n)) :
    (∀ i, (p : ZMod (p ^ n)) ^ s * a i = 0) ↔ n ≤ s + commonPrimePowerThreshold a := by
  rw [← commonPrimePowerThreshold_eq_top_iff hp, commonPrimePowerThreshold_mul_pow hp]
  constructor
  · intro h
    exact h.ge.trans (min_le_right n (s + commonPrimePowerThreshold a))
  · exact min_eq_left

variable [CommRingObj (C := Type) (ZMod (p ^ n))]

/-- The scaled coordinates are realized in the native order-`k` locus precisely when
`k+1` times the shifted, truncated threshold reaches the modulus exponent. -/
theorem exists_coord_mul_primePow_iff
    (hm : ∀ x y : ZMod (p ^ n), μ[ZMod (p ^ n)] (x, y) = x * y)
    (hz : ∀ x : ZMod (p ^ n), (0 : ZMod (p ^ n) ⟶ ZMod (p ^ n)) x = 0)
    (hp : p.Prime) (s k : ℕ) (a : Fin r → ZMod (p ^ n)) :
    (∃ x : higherInfinitesimalsTuple (ZMod (p ^ n)) k r,
      ∀ i, coord (ZMod (p ^ n)) k r i x = (p : ZMod (p ^ n)) ^ s * a i) ↔
      n ≤ (k + 1) * min n (s + commonPrimePowerThreshold a) := by
  rw [exists_coord_primePower_iff hm hz hp, commonPrimePowerThreshold_mul_pow hp]

end CategoryTheory.higherInfinitesimalsTuple
