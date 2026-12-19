/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.Quasimodular.PhiTransform

/-! Tests for the quasimodular layer: the `S`-transformation of Viazovska's `φ₀` and the
`q`-expansion of `E₂`. -/

open EisensteinSeries MathlibExt.Quasimodular
open scoped Real

-- `S` fixes `i`, so the `S`-transformation of `φ₀` relates `φ₂' i` and `φ₄' i`.
example :
    (12 * Complex.I) / (π * (UpperHalfPlane.I : ℂ)) * φ₂' UpperHalfPlane.I +
      36 / (π ^ 2 * (UpperHalfPlane.I : ℂ) ^ 2) * φ₄' UpperHalfPlane.I = 0 := by
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.modular_S_smul]
    ext
    simp
  have h := φ₀_S_transform UpperHalfPlane.I
  rw [hSI] at h
  linear_combination h

-- The constant term of the `q`-expansion of `E₂` is `1` and the first coefficient is `-24`.
example (z : UpperHalfPlane) :
    E2 z = 1 - 24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
      Complex.exp (2 * π * Complex.I * (n : ℂ) * (z : ℂ)) :=
  E₂_eq_sigma_qexp z
