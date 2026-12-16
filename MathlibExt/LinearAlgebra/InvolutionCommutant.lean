/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.NoncommRing

/-!
# Endomorphisms commuting with an involution

Let `σ` be an involution (`σ * σ = 1`) of a vector space over a field of characteristic zero.
An endomorphism `a` satisfies `σ * a * σ = a` (equivalently commutes with `σ`) if and only if
`(1 + σ) * a * (1 - σ) = 0` and `(1 - σ) * a * (1 + σ) = 0`, i.e. `a` has no off-diagonal blocks for
the decomposition into the `±1`-eigenspaces of `σ`.

## Main results

* `Module.End.mul_mul_eq_self_iff_of_mul_self_eq_one`
-/

@[expose] public section

namespace Module.End

/-- If `σ * σ = 1` (over a field of characteristic zero), then `σ * a * σ = a` if and only if
`(1 + σ) * a * (1 - σ) = 0` and `(1 - σ) * a * (1 + σ) = 0`. -/
theorem mul_mul_eq_self_iff_of_mul_self_eq_one {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V]
    (σ a : Module.End k V) (hσ : σ * σ = 1) :
    σ * a * σ = a ↔ (1 + σ) * a * (1 - σ) = 0 ∧ (1 - σ) * a * (1 + σ) = 0 := by
  constructor
  · intro h
    have hcomm : a * σ = σ * a := by
      have h1 : σ * (σ * a * σ) = σ * a := by
        conv_lhs => rw [h]
      have h2 : σ * (σ * a * σ) = a * σ := by
        have : σ * (σ * a * σ) = (σ * σ) * a * σ := by noncomm_ring
        rw [this, hσ, one_mul]
      rw [← h1, h2]
    have hσa : σ * a * σ = a := h
    constructor
    · have : (1 + σ) * a * (1 - σ) = a - a * σ + (σ * a - σ * a * σ) := by noncomm_ring
      rw [this, hcomm, hσa]; abel
    · have : (1 - σ) * a * (1 + σ) = a + a * σ - (σ * a + σ * a * σ) := by noncomm_ring
      rw [this, hcomm, hσa]; abel
  · intro ⟨h1, h2⟩
    have sum : (2 : k) • (a - σ * a * σ) = 0 := by
      have hsum : (1 + σ) * a * (1 - σ) + (1 - σ) * a * (1 + σ) = 0 := by
        rw [h1, h2, add_zero]
      have expand :
          (1 + σ) * a * (1 - σ) + (1 - σ) * a * (1 + σ) = (2 : k) • (a - σ * a * σ) := by
        simp only [two_smul]; noncomm_ring
      rw [← expand]; exact hsum
    have h2ne : (2 : k) ≠ 0 := two_ne_zero
    have hdiff : a - σ * a * σ = 0 := by
      cases smul_eq_zero.mp sum with
      | inl h => exact absurd h h2ne
      | inr h => exact h
    exact (sub_eq_zero.mp hdiff).symm

end Module.End
