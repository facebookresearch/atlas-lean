/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses

/-!
# Tests for the square classes of $\mathbb{Q}_p$
-/

set_option autoImplicit false

@[expose] public section

namespace PadicSquareClassesTest

/-- The odd criterion with the source's binders. -/
example (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r : ℤ) (u : ℤ_[p]ˣ) :
    IsSquare ((p : ℚ_[p]) ^ r * ((u : ℤ_[p]) : ℚ_[p])) ↔
      Even r ∧ IsSquare (PadicInt.toZMod (u : ℤ_[p])) :=
  Padic.isSquare_zpow_mul_iff_of_ne_two hp2 r u

/-- The prime $p$ itself is never a square in $\mathbb{Q}_p$. -/
example (p : ℕ) [Fact p.Prime] : ¬IsSquare (p : ℚ_[p]) := by
  have h := Padic.isSquare_zpow_mul_iff (p := p) 1 1
  simp only [zpow_one, Units.val_one, PadicInt.coe_one, mul_one] at h
  rw [h]
  rintro ⟨⟨k, hk⟩, -⟩
  omega

/-- $3 \equiv 3 \pmod 8$, so $3$ is not a square in $\mathbb{Q}_2$. -/
example : ¬IsSquare (3 : ℚ_[2]) := by
  have hu : IsUnit (3 : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h ↦ ?_)
    have h' : ‖((3 : ℤ) : ℤ_[2])‖ < 1 := by exact_mod_cast h
    rw [PadicInt.norm_int_lt_one_iff_dvd] at h'
    omega
  have h := Padic.isSquare_two_zpow_mul_iff 0 hu.unit
  simp only [zpow_zero, one_mul, IsUnit.unit_spec] at h
  have h3 : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := rfl
  rw [h3] at h
  rw [h, map_ofNat]
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- Square classes of $\mathbb{Q}_3$: four of them. -/
example : Nat.card (ℚ_[3]ˣ ⧸ (powMonoidHom 2 : ℚ_[3]ˣ →* ℚ_[3]ˣ).range) = 4 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  Padic.card_units_quotient_squares_of_ne_two (by decide)

/-- Square classes of $\mathbb{Q}_2$: eight of them. -/
example : Nat.card (ℚ_[2]ˣ ⧸ (powMonoidHom 2 : ℚ_[2]ˣ →* ℚ_[2]ˣ).range) = 8 :=
  Padic.card_units_quotient_squares_two

end PadicSquareClassesTest
