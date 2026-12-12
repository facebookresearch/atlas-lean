/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Multiples detected by a coprime factor

For `g, b ≠ 0` and `a` coprime to `b`, the elements `α < g b` with `g b ∣ α (g a)` are exactly the multiples
`k b` with `k < g`.

## Main declarations

* `Nat.filter_range_dvd_mul_eq_image_mul_of_coprime`
-/

@[expose] public section

namespace Nat

/-- For `g ≠ 0`, `b ≠ 0` and `Coprime a b`, `{α < g b | g b ∣ α (g a)} = {k b | k < g}`. -/
theorem filter_range_dvd_mul_eq_image_mul_of_coprime (g a b : ℕ) (hg : g ≠ 0) (hb : b ≠ 0)
    (hab : Nat.Coprime a b) :
    (Finset.range (g * b)).filter (fun α => g * b ∣ α * (g * a)) =
      (Finset.range g).image (fun k => k * b) := by
  ext α
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hαlt, hdiv⟩
    have hba : b ∣ α * a := by
      rcases hdiv with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg)
      calc
        g * (α * a) = α * (g * a) := by ac_rfl
        _ = (g * b) * c := hc
        _ = g * (b * c) := by ac_rfl
    have hbα : b ∣ α := (hab.symm.dvd_mul_right).mp hba
    rcases hbα with ⟨k, hk⟩
    rw [hk] at hαlt
    rw [Nat.mul_comm g b] at hαlt
    have hkg := (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hb)).mp hαlt
    refine ⟨k, hkg, ?_⟩
    calc
      k * b = b * k := Nat.mul_comm k b
      _ = α := hk.symm
  · rintro ⟨k, hkg, rfl⟩
    constructor
    · exact (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hb)).2 hkg
    · refine ⟨k * a, ?_⟩
      ac_rfl

end Nat
