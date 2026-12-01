/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.AngularWaveMultipliers

/-! # Convention tests for angular-frequency wave multipliers -/

open AngularFourier MeasureTheory
open scoped RealInnerProductSpace

variable {n : ℕ}

example (f : EuclideanSpace ℝ (Fin 1) → ℂ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    fourier f ξ = ∫ x, Complex.exp (↑(-⟪x, ξ⟫) * Complex.I) * f x :=
  fourier_eq_integral f ξ

-- Dimension two checks the power of the normalizing factor as well as the sign.
example (g : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    fourierInv g x =
      ((2 * Real.pi) ^ (2 : ℕ))⁻¹ • (∫ ξ, Complex.exp (↑⟪x, ξ⟫ * Complex.I) * g ξ) :=
  fourierInv_eq_integral g x

example (g : EuclideanSpace ℝ (Fin 0) → ℂ) : fourierInv g 0 = ∫ ξ, g ξ := by
  simp [fourierInv_eq_integral]

-- At unit time and unit frequency the phase is angular, not cyclic.
example (ξ : EuclideanSpace ℝ (Fin 1)) (hξ : ‖ξ‖ = 1) :
    halfWaveSymbol 1 ξ = Complex.exp (-Complex.I) := by
  simp [halfWaveSymbol, hξ]

example (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    halfWave 0 f x = fourierInv (fourier f) x := by
  simp [halfWave, multiplier, halfWaveSymbol]

-- Nonzero time checks that the symbol is actually applied to the transformed input.
example (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    halfWave 1 f =
      fourierInv (fun ξ ↦ Complex.exp (-(↑‖ξ‖ * Complex.I)) * fourier f ξ) := by
  simp [halfWave, multiplier, halfWaveSymbol]

-- A non-unit frequency distinguishes the linear wave phase from a quadratic phase.
example (ξ : EuclideanSpace ℝ (Fin 1)) (hξ : ‖ξ‖ = 2) :
    halfWaveSymbol 1 ξ = Complex.exp (-((2 : ℂ) * Complex.I)) := by
  simp [halfWaveSymbol, hξ]

-- With nonzero frequency and log power one, the square root cannot be dropped.
example (ξ : EuclideanSpace ℝ (Fin 1)) (hξ : ‖ξ‖ = 2) :
    logBesselSymbol 0 1 ξ = Real.log (2 + Real.sqrt 5) := by
  norm_num [logBesselSymbol, besselSymbol, hξ, Real.rpow_one]

example (ξ : EuclideanSpace ℝ (Fin n)) : besselSymbol (-2) ξ = (1 + ‖ξ‖ ^ 2)⁻¹ := by
  have h : 0 ≤ 1 + ‖ξ‖ ^ 2 := add_nonneg zero_le_one (sq_nonneg _)
  rw [besselSymbol, neg_div, div_self two_ne_zero, Real.rpow_neg h, Real.rpow_one]

example (s B : ℝ) : logBesselSymbol (n := n) s B 0 = Real.log (2 + 1) ^ B := by
  simp [logBesselSymbol, besselSymbol]

example (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    logBesselPotential s 0 f = besselPotential s f := by
  simp [logBesselPotential, besselPotential, logBesselSymbol]

-- Check the literal closed interval: the endpoints themselves are Lebesgue-null.
example : observationMeasure n =
    (volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict (Set.Icc (1 : ℝ) 2)) := rfl
