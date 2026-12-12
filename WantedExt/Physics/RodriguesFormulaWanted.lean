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
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Physlib.Mathematics.Modules.CrossProductMatrix

/-! # Rodrigues' formula and exponential coordinates of rotations -/

namespace WantedExt.Physics

open Matrix
open scoped Matrix

/-- **Rodrigues' formula and exponential coordinates of rotations.** Write `[u]` for
`Matrix.crossProductMatrix u`, the skew-symmetric matrix acting by `x ↦ u × x`. For every unit
axis `u` and every real angle `θ`, the matrix exponential of `θ • [u]` is
`I + sin θ • [u] + (1 - cos θ) • [u]²`. This matrix is in `SO(3)`, fixes `u`, and sends each
`x` orthogonal to `u` to `cos θ • x + sin θ • (u × x)`.

Every `R` in `SO(3)` has such a representation with a unit axis `u` and `θ ∈ [0, π]`. Its trace
is `1 + 2 * cos θ`. If `R ≠ I` and `trace R ≠ -1`, the axis and angle in this range are unique
and `[u] = (R - Rᵀ) / (2 * sin θ)` (division here means scalar multiplication by the reciprocal).

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press (2017), §3.2.3.2, Proposition 3.11 and Eq. (3.51), and §3.2.3.3, Eqs. (3.54)
and (3.61) and the matrix-logarithm algorithm. The source gives the geometric rotation action
and uniqueness of the interior exponential-coordinate vector. It does not separately prove the
axis-fixing and perpendicular-plane equalities or state uniqueness in the unit-axis/angle pair
form used here. -/
public theorem_wanted rodrigues_formula_and_exponential_coordinates :
    let expRotation (u : Fin 3 → ℝ) (θ : ℝ) :=
      NormedSpace.exp (θ • crossProductMatrix u)
    let represents (R : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) (θ : ℝ) :=
      dotProduct u u = 1 ∧ θ ∈ Set.Icc 0 Real.pi ∧ R = expRotation u θ
    (∀ (u : Fin 3 → ℝ) (θ : ℝ), dotProduct u u = 1 →
      let W := crossProductMatrix u
      let R := expRotation u θ
      R = 1 + Real.sin θ • W + (1 - Real.cos θ) • (W ^ 2) ∧
      R ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ R *ᵥ u = u ∧
      (∀ x : Fin 3 → ℝ, dotProduct u x = 0 →
        R *ᵥ x = Real.cos θ • x + Real.sin θ • (u ⨯₃ x))) ∧
    ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ specialOrthogonalGroup (Fin 3) ℝ →
      (∃ u θ, represents R u θ) ∧
      ∀ u θ, represents R u θ →
        R.trace = 1 + 2 * Real.cos θ ∧
        (R ≠ 1 → R.trace ≠ -1 →
          crossProductMatrix u = (2 * Real.sin θ)⁻¹ • (R - Rᵀ) ∧
          ∀ u' θ', represents R u' θ' → u' = u ∧ θ' = θ)

end WantedExt.Physics
