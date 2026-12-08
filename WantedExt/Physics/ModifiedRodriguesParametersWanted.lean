/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.QuaternionRotation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Modified Rodrigues parameters and quaternion stereographic projection -/

open scoped Quaternion ContDiff

namespace WantedExt.Physics

/-- **Imaginary coordinates of a quaternion.** Imaginary quaternion coordinates with the
Euclidean norm. -/
public def imaginaryCoordinates (q : ℍ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (QuaternionRotation.imCoords q)

/-- **Cross-product matrix of a vector.** The matrix of the existing cross product in the
standard basis. -/
public noncomputable def crossMatrix (σ : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (crossProduct (WithLp.ofLp σ))

/-- Modified Rodrigues parameters: the stereographic chart from unit real quaternions
with scalar part different from `-1` to Euclidean three-space, defined by
`σ = qᵥ / (1 + q₀)`. The requested data are a chart equivalence carrying this formula,
the globally smooth inverse with positive denominator, and compatibility with the
existing active rotation action `v ↦ q * v * star q` and its rational matrix formula.
The closed unit ball covers all rotations and corresponds to nonnegative scalar part
and angles of magnitude at most `π`; the exterior corresponds to negative scalar part
and angles of magnitude between `π` and `2π`. For a unit axis and angle in `(-2π, 2π)`,
the chart is `tan (φ / 4)` times the axis. The pole clause includes the endpoints of
`[-2π, 2π]` to specify the singularity at angle magnitude `2π`.

Sources: M. D. Shuster, *A survey of attitude representations*, Journal of the Astronautical
Sciences 41(4) (1993), 439–517, Section 3.3; H. Schaub and J. L. Junkins,
*Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, Section 3.8.1,
https://doi.org/10.2514/4.105210. -/
public def_wanted modifiedRodriguesParameters :
    {chart : {q : ℍ // ‖q‖ = 1 ∧ q.re ≠ -1} ≃ EuclideanSpace ℝ (Fin 3) //
      (∀ q, 0 < 1 + q.val.re ∧
        chart q = (1 + q.val.re)⁻¹ • imaginaryCoordinates q.val) ∧
      (∀ σ : EuclideanSpace ℝ (Fin 3),
        0 < 1 + ‖σ‖ ^ 2 ∧
        (chart.symm σ).val.re = (1 - ‖σ‖ ^ 2) / (1 + ‖σ‖ ^ 2) ∧
        imaginaryCoordinates (chart.symm σ).val = (2 / (1 + ‖σ‖ ^ 2)) • σ) ∧
      ContDiff ℝ ∞ (fun σ => (chart.symm σ).val) ∧
      ContDiffOn ℝ ∞ (fun q : ℍ => (1 + q.re)⁻¹ • imaginaryCoordinates q)
        {q : ℍ | q.re ≠ -1} ∧
      (∀ σ : EuclideanSpace ℝ (Fin 3),
        (crossMatrix σ).transpose = -crossMatrix σ ∧
        ∀ v : EuclideanSpace ℝ (Fin 3),
          (crossMatrix σ).mulVec (WithLp.ofLp v) =
            crossProduct (WithLp.ofLp σ) (WithLp.ofLp v)) ∧
      (∀ u : unitary ℍ,
        (QuaternionRotation.unitaryHomSpecialOrthogonalGroup u : Matrix (Fin 3) (Fin 3) ℝ) =
          QuaternionRotation.rotMatrix (u : ℍ) ∧
        QuaternionRotation.rotMatrix (u : ℍ) =
          ((u : ℍ).re ^ 2 - ‖imaginaryCoordinates (u : ℍ)‖ ^ 2) •
              (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            (2 : ℝ) • Matrix.vecMulVec (WithLp.ofLp (imaginaryCoordinates (u : ℍ)))
              (WithLp.ofLp (imaginaryCoordinates (u : ℍ))) +
            (2 * (u : ℍ).re) • crossMatrix (imaginaryCoordinates (u : ℍ))) ∧
      (∀ σ : EuclideanSpace ℝ (Fin 3),
        QuaternionRotation.rotMatrix (chart.symm σ).val =
          1 + ((1 + ‖σ‖ ^ 2) ^ 2)⁻¹ •
            ((8 : ℝ) • (crossMatrix σ) ^ 2 +
              (4 * (1 - ‖σ‖ ^ 2)) • crossMatrix σ) ∧
        QuaternionRotation.rotMatrix (chart.symm σ).val ∈
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∃ σ : EuclideanSpace ℝ (Fin 3), ‖σ‖ ≤ 1 ∧
          QuaternionRotation.rotMatrix (chart.symm σ).val = (R : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (∀ q, (‖chart q‖ ≤ 1 ↔ 0 ≤ q.val.re) ∧ (1 < ‖chart q‖ ↔ q.val.re < 0)) ∧
      (∀ (q : ℍ) (hq : ‖q‖ = 1), 1 + q.re = 0 ↔ q = -1) ∧
      (∀ (q : ℍ) (e : EuclideanSpace ℝ (Fin 3)) (φ : ℝ)
        (hq : ‖q‖ = 1) (he : ‖e‖ = 1)
        (hreal : q.re = Real.cos (φ / 2))
        (him : imaginaryCoordinates q = Real.sin (φ / 2) • e)
        (hφlower : -(2 * Real.pi) < φ) (hφupper : φ < 2 * Real.pi),
        ∃ hpole : q.re ≠ -1,
          chart ⟨q, hq, hpole⟩ = Real.tan (φ / 4) • e ∧
          (‖chart ⟨q, hq, hpole⟩‖ ≤ 1 ↔ |φ| ≤ Real.pi) ∧
          (1 < ‖chart ⟨q, hq, hpole⟩‖ ↔ Real.pi < |φ| ∧ |φ| < 2 * Real.pi)) ∧
      (∀ (q : ℍ) (e : EuclideanSpace ℝ (Fin 3)) (φ : ℝ)
        (hq : ‖q‖ = 1) (he : ‖e‖ = 1)
        (hreal : q.re = Real.cos (φ / 2))
        (him : imaginaryCoordinates q = Real.sin (φ / 2) • e)
        (hφlower : -(2 * Real.pi) ≤ φ) (hφupper : φ ≤ 2 * Real.pi),
        q.re = -1 ↔ |φ| = 2 * Real.pi)}

end WantedExt.Physics
