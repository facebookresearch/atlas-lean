/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Abel

/-!
# Hilbert's Theorem 90 for an involutive field automorphism

Let `σ` be a nontrivial involutive automorphism of a field `F`. If `ε σ(ε) = 1`, then `ε = a⁻¹ σ(a)` for
some nonzero `a`. (This is the elementary form of Hilbert 90 for the quadratic extension `F / F^σ`.)

## Main declarations

* `RingEquiv.exists_eq_inv_mul_of_mul_apply_eq_one`
-/

@[expose] public section

namespace RingEquiv

/-- For a nontrivial involutive automorphism `σ` of a field and `ε σ ε = 1`, there is `a ≠ 0` with
`ε = a⁻¹ * σ a`. -/
theorem exists_eq_inv_mul_of_mul_apply_eq_one {F : Type*} [Field F] (σ : F ≃+* F)
    (hσ : σ ≠ RingEquiv.refl F) (hinvol : ∀ x : F, σ (σ x) = x)
    (ε : F) (hε : ε * σ ε = 1) :
    ∃ a : F, a ≠ 0 ∧ ε = a⁻¹ * σ a := by
  classical
  by_cases he : ε = -1
  · subst ε
    have hbex : ∃ b : F, σ b ≠ b := by
      by_contra hb
      apply hσ
      ext x
      have hx : σ x = x := by
        by_contra hx
        exact hb ⟨x, hx⟩
      simpa using hx
    obtain ⟨b, hb⟩ := hbex
    have hab : b - σ b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    refine ⟨b - σ b, hab, ?_⟩
    have hs : σ (b - σ b) = -(b - σ b) := by
      rw [map_sub, hinvol]
      abel
    calc
      -1 = -((b - σ b)⁻¹ * (b - σ b)) := by
        rw [inv_mul_cancel₀ hab]
      _ = (b - σ b)⁻¹ * (-(b - σ b)) := by
        rw [mul_neg]
      _ = (b - σ b)⁻¹ * σ (b - σ b) := by
        rw [hs]
  · have ha : 1 + σ ε ≠ 0 := by
      intro ha0
      apply he
      have hse : σ ε = -1 := by
        calc
          σ ε = (1 + σ ε) - 1 := by abel
          _ = -1 := by rw [ha0, zero_sub]
      calc
        ε = σ (σ ε) := (hinvol ε).symm
        _ = σ (-1) := congrArg σ hse
        _ = -1 := by simp
    refine ⟨1 + σ ε, ha, ?_⟩
    have hnorm : σ ε * ε = 1 := by
      calc
        σ ε * ε = ε * σ ε := mul_comm _ _
        _ = 1 := hε
    have hs : σ (1 + σ ε) = (1 + σ ε) * ε := by
      calc
        σ (1 + σ ε) = 1 + ε := by simp [hinvol]
        _ = ε + 1 := add_comm 1 ε
        _ = (1 + σ ε) * ε := by rw [add_mul, one_mul, hnorm]
    rw [hs]
    simp [ha]

end RingEquiv
