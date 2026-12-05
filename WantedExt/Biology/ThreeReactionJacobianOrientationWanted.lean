/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Orientation formula for the Jacobian determinant of three-reaction networks

The reduced Jacobian determinant of a rank-two mass-action network with three reactions,
its two-species form, and the planar orientation consequences.
-/

@[expose] public section

namespace WantedExt.Biology.ThreeReactionJacobianOrientationWanted

open scoped Matrix

/-- The mass-action vector field of the network with stoichiometric matrix `Γ` and source
matrix `Γl`: `x ↦ Γ *ᵥ v` where `v j = κ j * ∏ i, x i ^ Γl i j` is the rate of reaction `j`.
Source coefficients are natural numbers, so each rate is a monomial and the field is
polynomial, meaningful on the closed nonnegative orthant including its boundary. -/
noncomputable def massActionField {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ)
    (Γl : Matrix (Fin n) (Fin m) ℕ) (κ : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Γ *ᵥ (fun j => κ j * ∏ i, x i ^ Γl i j)

/-- The stoichiometric subspace: the range of the stoichiometric matrix `Γ`. -/
def stoichiometricSubspace {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range Γ.mulVecLin

/-- The reduced Jacobian determinant: the determinant of the Jacobian of the mass-action field
at `xbar`, acting on the stoichiometric subspace. It is `0` when the Jacobian does not preserve
that subspace (at a positive state the field takes values in the subspace, so the Jacobian
preserves it). -/
noncomputable def reducedJacobianDet {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ)
    (Γl : Matrix (Fin n) (Fin m) ℕ) (κ : Fin m → ℝ) (xbar : Fin n → ℝ) : ℝ := by
  classical
  exact
    let J := (fderiv ℝ (massActionField Γ Γl κ) xbar).toLinearMap
    let S := stoichiometricSubspace Γ
    if hJ : ∀ v ∈ S, J v ∈ S then
      LinearMap.det (LinearMap.codRestrict S (J.comp S.subtype) (fun c => hJ _ c.2))
    else 0

/-- The `2 × 2` minor of `Γt` on rows `i, j` (both columns). -/
def minor2 {n : ℕ} (Γt : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n) : ℝ :=
  Γt i 0 * Γt j 1 - Γt i 1 * Γt j 0

/-- `1 · (a × b)`: the sum of the components of the cross product, dotting with `(1, 1, 1)`. -/
def oneDotCross (a b : Fin 3 → ℝ) : ℝ :=
  ∑ k, crossProduct a b k

/-- The signed area (up to a factor of two) of the triangle with vertices `p 0, p 1, p 2` in
the plane: `det [p 1 - p 0, p 2 - p 0]`. It is nonzero exactly when the vertices span a
triangle. -/
def triangleDet (p : Fin 3 → (Fin 2 → ℝ)) : ℝ :=
  Matrix.det !![p 1 0 - p 0 0, p 1 1 - p 0 1; p 2 0 - p 0 0, p 2 1 - p 0 1]

/-- Two planar triangles have the same orientation: both signed areas are nonzero with the same
sign. -/
def SameOrientation (q p : Fin 3 → (Fin 2 → ℝ)) : Prop :=
  0 < triangleDet q * triangleDet p

/-- Two planar triangles have opposite orientations: their signed areas are nonzero with
opposite signs. -/
def OppositeOrientation (q p : Fin 3 → (Fin 2 → ℝ)) : Prop :=
  triangleDet q * triangleDet p < 0

/-- The autonomous system `ẋ = f x` has a periodic orbit in the nonnegative orthant: a
nonconstant `T`-periodic global integral curve taking values in the closed nonnegative
orthant, boundary included. -/
def HasNonnegPeriodicOrbit {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ T : ℝ, ∃ γ : ℝ → Fin n → ℝ, 0 < T ∧ IsIntegralCurve γ (fun _ x => f x) ∧
    (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t i, 0 ≤ γ t i

/-- **Orientation formula for the Jacobian determinant of three-reaction networks.**
For a mass-action network with `n` species, three reactions and rank two whose kernel is
spanned by a strictly positive (or strictly negative) vector `u = c × d`, the reduced Jacobian
determinant at a positive equilibrium `xbar` with rate vector `κ ∘ xbar ^ Γlᵀ = μ u` is
`μ |μ| |u 0 u 1 u 2|` times `∑ i < j, minor2 Γt i j / (xbar i xbar j) * oneDotCross aᵢ aⱼ`.
For two species this is `μ |μ| |u 0 u 1 u 2| / (xbar 0 xbar 1) * oneDotCross a₀ a₁`, using the
ordered rows `0, 1` (the paper's top-block-identity normalization, under which the minor
is `1`). Hence in a planar three-reaction system a nonzero determinant needs affinely
independent source complexes; `det J > 0` iff the reaction triangle has the same orientation
as the source triangle; opposite orientations make every positive equilibrium a saddle
(negative determinant) and rule out periodic orbits in the closed nonnegative orthant.
More generally, a rank-two system without trivial species in which every positive equilibrium
is a saddle has no periodic orbit in the closed nonnegative orthant. Source complexes have
natural-number coefficients, as in the source, so the field is polynomial on the closed
orthant; where boundary dynamics matters, the stoichiometric matrix is the difference of
target and source complexes. Positive rate constants, differentiability at positive states,
and trivial species (a zero row of `Γ`, constant along trajectories) follow the source's
standing assumptions; `Γt` has rank two since `Γ` does. The planar claim needs no separate
no-trivial-species hypothesis since rank two on two species forces both rows of `Γ` nonzero.

Source: M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic
mass-action systems", Studies in Applied Mathematics (2024), Sections 2.5, 3.1 and 3.3,
equations (7) and (8), Lemma 2, https://doi.org/10.1111/sapm.12639. -/
public theorem_wanted threeReaction_orientationFormula :
    (∀ (n : ℕ) (Γ : Matrix (Fin n) (Fin 3) ℝ) (Γl : Matrix (Fin n) (Fin 3) ℕ)
      (Γt : Matrix (Fin n) (Fin 2) ℝ)
      (c d : Fin n) (u : Fin 3 → ℝ) (κ : Fin 3 → ℝ) (xbar : Fin n → ℝ) (μ : ℝ),
      Module.finrank ℝ (LinearMap.range Γ.mulVecLin) = 2 →
      (∀ i j, Γ i j = Γt i 0 * Γ c j + Γt i 1 * Γ d j) →
      (Γt c 0 = 1 ∧ Γt c 1 = 0 ∧ Γt d 0 = 0 ∧ Γt d 1 = 1) →
      u = crossProduct (fun j => Γ c j) (fun j => Γ d j) →
      ((∀ j, 0 < u j) ∨ (∀ j, u j < 0)) →
      LinearMap.ker Γ.mulVecLin = Submodule.span ℝ {u} →
      (∀ j, 0 < κ j) →
      (∀ i, 0 < xbar i) →
      μ ≠ 0 →
      (∀ j, κ j * ∏ i, xbar i ^ Γl i j = μ * u j) →
      DifferentiableAt ℝ (massActionField Γ Γl κ) xbar →
      (∀ v ∈ stoichiometricSubspace Γ,
        fderiv ℝ (massActionField Γ Γl κ) xbar v ∈ stoichiometricSubspace Γ) →
      reducedJacobianDet Γ Γl κ xbar =
        μ * |μ| * |u 0 * u 1 * u 2| *
          ∑ i, ∑ j, if i < j then
            minor2 Γt i j / (xbar i * xbar j) *
              oneDotCross (fun r => (Γl i r : ℝ)) (fun r => (Γl j r : ℝ))
          else 0) ∧
    (∀ (Γ : Matrix (Fin 2) (Fin 3) ℝ) (Γl : Matrix (Fin 2) (Fin 3) ℕ)
      (u : Fin 3 → ℝ) (κ : Fin 3 → ℝ),
      Module.finrank ℝ (LinearMap.range Γ.mulVecLin) = 2 →
      u = crossProduct (fun j => Γ 0 j) (fun j => Γ 1 j) →
      ((∀ j, 0 < u j) ∨ (∀ j, u j < 0)) →
      LinearMap.ker Γ.mulVecLin = Submodule.span ℝ {u} →
      (∀ j, 0 < κ j) →
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ Γl i j = μ * u j) →
        DifferentiableAt ℝ (massActionField Γ Γl κ) xbar →
        LinearMap.det (fderiv ℝ (massActionField Γ Γl κ) xbar).toLinearMap =
          μ * |μ| * |u 0 * u 1 * u 2| / (xbar 0 * xbar 1) *
            oneDotCross (fun r => (Γl 0 r : ℝ)) (fun r => (Γl 1 r : ℝ))) ∧
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ Γl i j = μ * u j) →
        DifferentiableAt ℝ (massActionField Γ Γl κ) xbar →
        (LinearMap.det (fderiv ℝ (massActionField Γ Γl κ) xbar).toLinearMap ≠ 0 →
          triangleDet (fun j i => (Γl i j : ℝ)) ≠ 0)) ∧
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ Γl i j = μ * u j) →
        DifferentiableAt ℝ (massActionField Γ Γl κ) xbar →
        (0 < LinearMap.det (fderiv ℝ (massActionField Γ Γl κ) xbar).toLinearMap ↔
          SameOrientation (fun j i => Γ i j) (fun j i => (Γl i j : ℝ)))) ∧
      (OppositeOrientation (fun j i => Γ i j) (fun j i => (Γl i j : ℝ)) →
        (∀ (xbar : Fin 2 → ℝ),
          (∀ i, 0 < xbar i) →
          massActionField Γ Γl κ xbar = 0 →
          DifferentiableAt ℝ (massActionField Γ Γl κ) xbar →
          LinearMap.det (fderiv ℝ (massActionField Γ Γl κ) xbar).toLinearMap < 0) ∧
        (∀ (Γp : Matrix (Fin 2) (Fin 3) ℕ),
          (∀ i j, Γ i j = (Γp i j : ℝ) - (Γl i j : ℝ)) →
          ¬ HasNonnegPeriodicOrbit (massActionField Γ Γl κ)))) ∧
    (∀ (n m : ℕ) (Γ : Matrix (Fin n) (Fin m) ℝ) (Γl : Matrix (Fin n) (Fin m) ℕ)
      (Γp : Matrix (Fin n) (Fin m) ℕ) (κ : Fin m → ℝ),
      Module.finrank ℝ (LinearMap.range Γ.mulVecLin) = 2 →
      (∀ i j, Γ i j = (Γp i j : ℝ) - (Γl i j : ℝ)) →
      (∀ i, ∃ j, Γ i j ≠ 0) →
      (∀ j, 0 < κ j) →
      (∀ (xbar : Fin n → ℝ),
        (∀ i, 0 < xbar i) →
        massActionField Γ Γl κ xbar = 0 →
        DifferentiableAt ℝ (massActionField Γ Γl κ) xbar →
        reducedJacobianDet Γ Γl κ xbar < 0) →
      ¬ HasNonnegPeriodicOrbit (massActionField Γ Γl κ))

end WantedExt.Biology.ThreeReactionJacobianOrientationWanted
