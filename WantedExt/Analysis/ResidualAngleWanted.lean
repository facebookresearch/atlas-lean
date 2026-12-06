/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.CourantFischer
public import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Residual bound on the angle to an eigenspace -/

namespace MathlibExt.Analysis.Matrix.ResidualAngle

open MathlibExt.Analysis.InnerProductSpace.CourantFischer

/-- **Residual bound on the angle to an eigenspace.** For a Hermitian matrix `A` on a
finite-dimensional complex Euclidean space and a unit vector `u`, let `ρ` be its
Rayleigh value and `r = A u - ρ • u`. Choose an eigenvalue `μ₀` closest to `ρ`.
Assume another distinct eigenvalue exists and that the attained minimum `δ` of
`‖μ - ρ‖` over all eigenvalues `μ ≠ μ₀` is positive. If `Q` is the orthogonal
projector onto the whole eigenspace of `μ₀`, then `sin θ = ‖u - Q u‖ ≤ ‖r‖ / δ`,
where `θ` is the angle to that eigenspace. For a simple eigenvalue, the eigenspace
is the line spanned by any eigenvector, giving the angle to that eigenvector.
The real Rayleigh form equals the complex quadratic form because `A` is Hermitian.

Source: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, §3.2.2, Theorem 3.9 and its proof, with orthogonality to the whole
eigenspace when the eigenvalue is multiple. -/
theorem_wanted sin_angle_eigenspace_le_residual
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1)
    (ρ : ℝ) (hRayleigh : ρ = rayleighForm A.toEuclideanLin u)
    (r : EuclideanSpace ℂ n) (hr : r = A.toEuclideanLin u - (ρ : ℂ) • u)
    (μ₀ : ℂ) (hEigenvalue : Module.End.HasEigenvalue A.toEuclideanLin μ₀)
    (hclosest : ∀ μ : ℂ, Module.End.HasEigenvalue A.toEuclideanLin μ →
      ‖μ₀ - (ρ : ℂ)‖ ≤ ‖μ - (ρ : ℂ)‖)
    (hother : ∃ μ : ℂ, Module.End.HasEigenvalue A.toEuclideanLin μ ∧ μ ≠ μ₀)
    (δ : ℝ) (hgap : IsLeast
      ((fun μ : ℂ => ‖μ - (ρ : ℂ)‖) ''
        {μ : ℂ | Module.End.HasEigenvalue A.toEuclideanLin μ ∧ μ ≠ μ₀}) δ)
    (hδ : 0 < δ) :
    ‖u - (Module.End.eigenspace A.toEuclideanLin μ₀).starProjection u‖ ≤ ‖r‖ / δ

end MathlibExt.Analysis.Matrix.ResidualAngle
