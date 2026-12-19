/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.ThetaConstants.JacobiIdentity
import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Positivity
import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2E4E6
import MathlibExt.NumberTheory.ModularForms.SerreDerivative.AntiSerreDerPos
import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SerreDerivative

open EisensteinSeries
open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.ImaginaryAxis
  MathlibExt.Quasimodular MathlibExt.SerreDerivative
open UpperHalfPlane hiding I
open scoped Derivative
open Derivative

-- Jacobi's identity `Θ₂⁴ + Θ₄⁴ = Θ₃⁴`, and the discriminant as a product of theta constants.
example : H₂ + H₄ = H₃ :=
  jacobi_identity

example (τ : ℍ) : Δ τ = (H₂ τ * H₃ τ * H₄ τ) ^ 2 / 256 :=
  discriminant_eq_H₂_H₃_H₄ τ

-- `Θ₂⁴` and `Δ` are real and positive on the imaginary axis.
example : ResToImagAxis.Pos H₂ :=
  H₂_imag_axis_pos

example : ResToImagAxis.Pos Δ :=
  Delta_imag_axis_pos

-- The Serre derivative identity for `Θ₃⁴`: `∂₂ H₃ = (1/6) (H₂² - H₄²)`.
example : serreDerivative 2 H₃ = (1 / 6 : ℂ) • (H₂ ^ 2 - H₄ ^ 2) :=
  serreDerivative_H₃

-- Values of the theta constants: `Θ₃` is a Jacobi theta value, `H₂ → 0` and `H₄ → 1` at `i∞`,
-- `H₃` does not vanish, and `H₂(it)` is a positive real.
example (τ : ℍ) : Θ₃ τ = jacobiTheta₂ 0 τ :=
  Θ₃_as_jacobiTheta₂ τ

example (τ : ℍ) : Θ₃ τ = jacobiTheta τ :=
  Θ₃_eq_jacobiTheta τ

example : Filter.Tendsto H₂ atImInfty (nhds 0) :=
  H₂_tendsto_atImInfty

example : Filter.Tendsto H₄ atImInfty (nhds 1) :=
  H₄_tendsto_atImInfty

example (τ : ℍ) : H₃ τ ≠ 0 :=
  H₃_ne_zero τ

example : 0 < (H₂.resToImagAxis 1).re :=
  H₂_imag_axis_pos.2 1 one_pos

-- The monotonicity criterion `antiSerreDerPos` applied to `H₂`, whose weight-2 Serre derivative
-- `(1/6) H₂ (H₂ + 2 H₄)` is positive on the imaginary axis.
example : ResToImagAxis.Pos H₂ := by
  have hserre : ResToImagAxis.Pos (serreDerivative ((2 : ℤ) : ℂ) H₂) := by
    have h : serreDerivative ((2 : ℤ) : ℂ) H₂ =
        ((1 / 6 : ℝ) • (H₂ * (H₂ + (2 : ℝ) • H₄)) : ℍ → ℂ) := by
      rw [show ((2 : ℤ) : ℂ) = 2 by norm_num, serreDerivative_H₂]
      ext z
      simp [Complex.real_smul]
    rw [h]
    exact (H₂_imag_axis_pos.mul
      (H₂_imag_axis_pos.add (H₄_imag_axis_pos.smul two_pos))).smul (by norm_num)
  exact antiSerreDerPos (k := 2) mdifferentiable_H₂ hserre
    ⟨H₂_imag_axis_pos.1, 1, one_pos, fun t ht ↦ H₂_imag_axis_pos.2 t (one_pos.trans_le ht)⟩
