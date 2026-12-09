/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ExponentialStability
public import MathlibExt.Analysis.ODE.Duhamel
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

namespace ControlTheory.SteadyStateStep

open Filter
open scoped Matrix Topology

/-- **Steady-state step response of a stable linear system.** For compatible real
matrices `A`, `B`, `C`, `D`, with `A` Hurwitz, and a constant input `u`, `A` is
invertible. For every initial state `x₀`, the trajectory
`x(t) = exp(tA)(x₀ + A⁻¹Bu) - A⁻¹Bu` is the unique solution on `ℝ` of
`x' = Ax + Bu`, `x(0) = x₀`. The output `y(t) = Cx(t) + Du` converges as
`t → ∞` to `(D - CA⁻¹B)u = W(0)u`, where the real-parameter transfer matrix is
`W(s) = C(sI - A)⁻¹B + D`. The matrix `W(0)` is the dc gain. The dimensions
are finite and may be zero.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, §7.4, Exercise 7.4.4, p. 334 (the SISO
unit-input case); Proposition 7.3.3, p. 328, relates internal stability to uniform
BIBO stability. This states the corresponding matrix and arbitrary constant-input
formulation. -/
theorem_wanted solution_and_dc_gain {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (hA : A.IsHurwitz) (u : Fin m → ℝ) :
    let W : ℝ → Matrix (Fin p) (Fin m) ℝ := fun s => C * (s • 1 - A)⁻¹ * B + D
    IsUnit A ∧ W 0 = D - C * A⁻¹ * B ∧
      ∀ x₀ : Fin n → ℝ,
        let q := A⁻¹ *ᵥ (B *ᵥ u)
        let x : ℝ → Fin n → ℝ := fun t => NormedSpace.exp (t • A) *ᵥ (x₀ + q) - q
        let y : ℝ → Fin p → ℝ := fun t => C *ᵥ x t + D *ᵥ u
        x 0 = x₀ ∧
          (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u) t) ∧
          (∀ z : ℝ → Fin n → ℝ, z 0 = x₀ →
            (∀ t : ℝ, HasDerivAt z (A *ᵥ z t + B *ᵥ u) t) → z = x) ∧
          Tendsto y atTop (𝓝 ((D - C * A⁻¹ * B) *ᵥ u))

end ControlTheory.SteadyStateStep
