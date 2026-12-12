/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryPriorRecalibration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (a b : I → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (na : (∑ i, a i) = 1) (nb : (∑ i, b i) = 1) (diff : a ≠ b) (u t : ℝ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let m := fun s i => s * a i + (1 - s) * b i
    (∑ i, m u i * (t * a i / m t i)) = t ↔ t = u := by
  intro m
  obtain ⟨eq, _, lt⟩ := (binary_prior_recalibration a b pa pb na nb diff u t hu ht).1 t ht
  let q := ∑ i, a i * b i / m t i
  change (∑ i, m u i * (t * a i / m t i)) - u = q * (t - u) at eq
  change q < 1 at lt
  constructor
  · intro h; rw [h] at eq
    exact sub_eq_zero.mp (by
      by_contra ne; exact lt.ne (mul_right_cancel₀ ne (by simpa using eq.symm)))
  · rintro rfl; rw [sub_self, mul_zero] at eq; exact sub_eq_zero.mp eq
