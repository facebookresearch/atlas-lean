/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-! # Spin-one-half rotation operators -/

open Matrix Complex
open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

namespace WantedExt.Physics

/-- For a real unit axis `n`, let `σ = ![spinHalfJx 2, spinHalfJy 2, spinHalfJz 2]`, the
Pauli matrices in the spin-up/spin-down basis along the third axis. Write
`nσ n = n 0 • σ 0 + n 1 • σ 1 + n 2 • σ 2` with complex scalar action, and define the
active state rotation by the matrix exponential `U n θ = exp ((-i * θ / 2) • nσ n)`.
The hypothesis `hUnit` expresses Euclidean unit length by the sum of squared coordinates.
For unrestricted real angles:

1. `U n θ = cos (θ / 2) • 1 - (i * sin (θ / 2)) • nσ n`;
2. `U n θ` is special unitary, rotations about the same axis compose by adding angles,
   and `(U n θ)ᴴ = U n (-θ) = (U n θ)⁻¹`;
3. `U n (2 * π) = -1`, and `U n θ = 1` exactly when `θ = 4 * π * k` for an integer `k`;
4. for the third, second and first coordinate axes, the matrices are respectively
   `!![exp (-i * θ / 2), 0; 0, exp (i * θ / 2)]`,
   `!![cos (θ / 2), -sin (θ / 2); sin (θ / 2), cos (θ / 2)]`, and
   `!![cos (θ / 2), -i * sin (θ / 2); -i * sin (θ / 2), cos (θ / 2)]`.

The identity criterion is equality of operators on all spinors, including their phases.
Feynman's passive coordinate rotations use the opposite angle `U n (-θ)`: about the
third axis the up amplitude is multiplied by `exp (i * φ / 2)`, and `U ![0, 1, 0] (-π)`
maps `![C₊, C₋]` to `![C₋, -C₊]`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, Sections 6-1 through 6-5 and 17-6,
[official online edition](https://www.feynmanlectures.caltech.edu/III_06.html#Ch6-S3),
for the coordinate-rotation amplitudes and full-turn sign. -/
public theorem_wanted spinHalf_rotation_operators (n : Fin 3 → ℝ)
    (hUnit : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![spinHalfJx 2, spinHalfJy 2, spinHalfJz 2]
    let nσ : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun a =>
      (a 0 : ℂ) • σ 0 + (a 1 : ℂ) • σ 1 + (a 2 : ℂ) • σ 2
    let U : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun a θ =>
      NormedSpace.exp ((-I * (θ : ℂ) / 2) • nσ a)
    (∀ θ : ℝ, U n θ = (Real.cos (θ / 2) : ℂ) • 1 -
      (I * (Real.sin (θ / 2) : ℂ)) • nσ n) ∧
    (∀ θ : ℝ, U n θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ θ φ : ℝ, U n θ * U n φ = U n (θ + φ)) ∧
    (∀ θ : ℝ, (U n θ)ᴴ = U n (-θ) ∧ U n (-θ) = (U n θ)⁻¹) ∧
    U n (2 * Real.pi) = -1 ∧
    (∀ θ : ℝ, U n θ = 1 ↔ ∃ k : ℤ, θ = 4 * Real.pi * (k : ℝ)) ∧
    (∀ θ : ℝ,
      U ![0, 0, 1] θ = !![Complex.exp (-I * (θ : ℂ) / 2), 0;
        0, Complex.exp (I * (θ : ℂ) / 2)] ∧
      U ![0, 1, 0] θ = !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
        (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] ∧
      U ![1, 0, 0] θ = !![(Real.cos (θ / 2) : ℂ), -I * (Real.sin (θ / 2) : ℂ);
        -I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]) ∧
    (∀ (φ : ℝ) (C : Fin 2 → ℂ),
      (U ![0, 0, 1] (-φ) *ᵥ C) 0 = Complex.exp (I * (φ : ℂ) / 2) * C 0) ∧
    (∀ C : Fin 2 → ℂ, U ![0, 1, 0] (-Real.pi) *ᵥ C = ![C 1, -C 0])

end WantedExt.Physics
