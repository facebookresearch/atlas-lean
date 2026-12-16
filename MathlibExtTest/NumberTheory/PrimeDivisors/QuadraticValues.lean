/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeDivisors.QuadraticValues

-- An inert prime power cannot divide the sum of two squares with coprime-to-3 coordinates.
example (x y : ℤ) : (81 : ℤ) ∣ x ^ 2 + y ^ 2 ↔ (9 : ℤ) ∣ x ∧ (9 : ℤ) ∣ y := by
  have h : ¬IsSquare (-1 : ZMod 3) := fun h ↦ (ZMod.exists_sq_eq_neg_one_iff.mp h) rfl
  simpa using Int.even_power_dvd_binary_norm_iff (p := 3) (D := -1) (by simpa using h) 2 x y

example : (∃ x : ℤ, (2 : ℤ) ∣ x ^ 2 + 1) ∧
    (∃ x : ℤ, (2 : ℤ) ∣ x ^ 2 - 2) ∧ (∃ x : ℤ, (2 : ℤ) ∣ x ^ 2 + 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := Int.primes_dividing_quadratic_values Nat.prime_two
  exact ⟨h₁.mpr (Or.inl rfl), h₂.mpr (Or.inl rfl), h₃.mpr (Or.inl rfl)⟩
