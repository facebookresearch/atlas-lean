/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Magnification of a thin gravitational lens -/

open Filter Metric MeasureTheory Polynomial Topology
open scoped Manifold

namespace WantedExt.Physics

/-- **Magnification of a thin gravitational lens.** Let `U ⊆ ℝ²` be open (`ℝ²` with its
Euclidean structure and Lebesgue measure) and let the lensing potential `ψ` be `C²` on `U`. The
lens map `β θ = θ - ∇ψ θ` sends image-plane angles to source-plane angles. Write
`ψᵢⱼ θ = D²ψ θ (eᵢ, eⱼ)` for the second partial derivatives (coordinates `0, 1` play the roles
of `1, 2`), and define the convergence `κ = (ψ₁₁ + ψ₂₂) / 2`, the shear `γ₁ = (ψ₁₁ - ψ₂₂) / 2`,
`γ₂ = ψ₁₂`, `|γ| = √(γ₁² + γ₂²)`, the matrix
`A = !![1 - κ - γ₁, -γ₂; -γ₂, 1 - κ + γ₁]` and `μ = 1 / ((1 - κ)² - |γ|²)`, taken to be `0`
where the denominator vanishes. At a regular image (`det A ≠ 0`), `μ = 1 / det A` is the signed
magnification of Narayan and Bartelmann, Eq. (60); at a critical point (`det A = 0`) the value
`μ = 0` is an auxiliary convention, not a finite magnification. Then, at every point of `U`:

1. `A` is the Jacobian matrix of `β`: its `(i, j)` entry is `∂βᵢ / ∂θⱼ`;
2. the eigenvalues of `A` are `1 - κ - |γ|` and `1 - κ + |γ|` (its characteristic polynomial
   is `(X - (1 - κ - |γ|)) (X - (1 - κ + |γ|))`);
3. `det A = (1 - κ)² - |γ|²`, so `μ = 1 / det A`;
4. at every `θ₀ ∈ U` with `det A(θ₀) ≠ 0`, `β` is a `C¹` local diffeomorphism at `θ₀`, and the
   ratio `area (B(θ₀, r)) / area (β '' B(θ₀, r))` tends to `|μ(θ₀)|` as `r → 0⁺`;
5. weak lensing: if `|κ| + |γ| ≤ ε < 1 / 2`, then `μ = 1 + 2κ + O(ε²)`; the error term is
   stated with the explicit lens-independent constant `|μ - (1 + 2κ)| ≤ 16 ε²`.

At a regular image, the sign of `μ`, that of `det A`, is the parity of the image; this is a
name, not a claim.

Source: R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*,
arXiv:astro-ph/9606001v2 (1997), Section 3.2, Eqs. (51)–(60), which give the Jacobian matrix,
its determinant and the signed magnification. The ball-area limit (item 4) and the explicit
weak-lensing estimate (item 5) are consequences in this formulation, not statements printed in
Eqs. (51)–(60). -/
public theorem_wanted thinLens_magnification (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsOpen U)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (hψ : ContDiffOn ℝ 2 ψ U) :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
    let ψ₂ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i j θ => fderiv ℝ (fderiv ℝ ψ) θ (e i) (e j)
    let β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ => θ - gradient ψ θ
    let κ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => (ψ₂ 0 0 θ + ψ₂ 1 1 θ) / 2
    let γ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => (ψ₂ 0 0 θ - ψ₂ 1 1 θ) / 2
    let γ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => ψ₂ 0 1 θ
    let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => √(γ₁ θ ^ 2 + γ₂ θ ^ 2)
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun θ =>
      !![1 - κ θ - γ₁ θ, -γ₂ θ; -γ₂ θ, 1 - κ θ + γ₁ θ]
    let μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => 1 / ((1 - κ θ) ^ 2 - γ θ ^ 2)
    (∀ θ ∈ U, ∀ i j : Fin 2, fderiv ℝ β θ (e j) i = A θ i j) ∧
    (∀ θ ∈ U, (A θ).charpoly = (X - C (1 - κ θ - γ θ)) * (X - C (1 - κ θ + γ θ))) ∧
    (∀ θ ∈ U, (A θ).det = (1 - κ θ) ^ 2 - γ θ ^ 2) ∧
    (∀ θ₀ ∈ U, (A θ₀).det ≠ 0 →
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 β θ₀ ∧
      Tendsto (fun r : ℝ => volume (ball θ₀ r) / volume (β '' ball θ₀ r)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal |μ θ₀|))) ∧
    ∀ θ ∈ U, ∀ ε : ℝ, |κ θ| + γ θ ≤ ε → ε < 1 / 2 → |μ θ - (1 + 2 * κ θ)| ≤ 16 * ε ^ 2

end WantedExt.Physics
