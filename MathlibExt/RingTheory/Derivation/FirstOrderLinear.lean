/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# First-order linear equations for derivations

Let `D` be a derivation of a field `A` and suppose `η ≠ 0` solves `D η + q η = 0`. Then `ψ` solves
the same equation if and only if `ψ / η` is a constant of `D`: by the Leibniz rule,
`D ψ + q ψ = η D (ψ η⁻¹)`.
-/

@[expose] public section

namespace Derivation

/-- If `η ≠ 0` solves `D η + q η = 0`, then `ψ` solves `D ψ + q ψ = 0` exactly when
`D (ψ / η) = 0`. -/
theorem add_mul_eq_zero_iff_map_mul_inv_eq_zero {R A : Type*} [CommRing R] [Field A]
    [Algebra R A]
    (D : Derivation R A A) (q η : A) (hη : η ≠ 0)
    (hηsol : D η + q * η = 0) (ψ : A) :
    (D ψ + q * ψ = 0) ↔ D (ψ * η⁻¹) = 0 := by
  have key : D ψ + q * ψ = η * D (ψ * η⁻¹) := by
    have h1 := D.leibniz (ψ * η⁻¹) η
    simp only [smul_eq_mul] at h1
    have h2 : (ψ * η⁻¹) * η = ψ := by field_simp
    rw [h2] at h1
    have h3 : ψ * η⁻¹ * D η = -(q * ψ) := by
      have hDη : D η = -(q * η) := by linear_combination hηsol
      rw [hDη]; field_simp
    linear_combination h1 + h3
  constructor
  · intro h
    have h1 : η * D (ψ * η⁻¹) = 0 := by rw [← key]; exact h
    exact (mul_eq_zero.mp h1).resolve_left hη
  · intro h
    have key' := key
    rw [h, mul_zero] at key'
    exact key'

end Derivation
