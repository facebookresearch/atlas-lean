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
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency

/-!
# Orientation formula for the Jacobian determinant of three-reaction networks

The reduced Jacobian determinant of a rank-two mass-action network with three reactions,
its two-species form and the planar orientation consequences, and the absence of periodic
orbits in rank-two networks whose positive equilibria are all saddles. Networks are
`MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork`, with its mass-action field and
stoichiometric subspace.
-/

@[expose] public section

namespace WantedExt.Biology.ThreeReactionJacobianOrientationWanted

open scoped Matrix
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The stoichiometric matrix of a network: column `j` is the reaction vector
`prod j - src j`. -/
def stoichMatrix {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => (N.prod j i : ℝ) - N.src j i

/-- The reduced Jacobian determinant: the determinant of the Jacobian of the mass-action field
with rate constants `κ` at `xbar`, acting on the stoichiometric subspace. It is `0` when the
Jacobian does not map that subspace into itself. -/
noncomputable def reducedJacobianDet {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (xbar : Fin n → ℝ) : ℝ := by
  classical
  exact
    let J := (fderiv ℝ (N.massActionField κ) xbar).toLinearMap
    let S := N.stoichiometricSubspace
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
the plane: `det [p 1 - p 0, p 2 - p 0]`. -/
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
Let `N` be a mass-action network with `n` species and three reactions, with
nonnegative-integer source complexes `N.src j`, stoichiometric matrix `Γ` (column `j` is
`N.prod j - N.src j`) of rank two, and positive rate constants `κ`. Suppose the kernel of `Γ`
is spanned by a strictly positive (or strictly negative) vector `u = c × d`, where rows `c, d`
of `Γ` span its row space and `Γ = Γt [c; d]`. Then the reduced Jacobian determinant at a
positive equilibrium `xbar` with rate vector `κ ∘ xbar ^ src = μ u` is
`μ |μ| |u 0 u 1 u 2|` times `∑ i < j, minor2 Γt i j / (xbar i xbar j) * oneDotCross aᵢ aⱼ`,
where `aᵢ` is the vector of source coefficients of species `i`. For two species this is
`μ |μ| |u 0 u 1 u 2| / (xbar 0 xbar 1) * oneDotCross a₀ a₁`, using the ordered rows `0, 1` (the
paper's top-block-identity normalization, under which the minor is `1`). Hence in a planar
three-reaction system a nonzero determinant needs affinely independent source complexes;
`det J > 0` iff the reaction triangle has the same orientation as the source triangle; and
opposite orientations make every positive equilibrium a saddle (negative determinant) and
rule out periodic orbits in the closed nonnegative orthant. Differentiability at positive
states follows the source's standing assumptions; `Γt` has rank two since `Γ` does.

Source: M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic
mass-action systems", Studies in Applied Mathematics (2024), Sections 2.5, 3.1 and 3.3,
equations (7) and (8), Lemma 2, https://doi.org/10.1111/sapm.12639. -/
public theorem_wanted threeReaction_orientationFormula :
    (∀ (n : ℕ) (N : ReactionNetwork (Fin n) (Fin 3)) (Γt : Matrix (Fin n) (Fin 2) ℝ)
      (c d : Fin n) (u : Fin 3 → ℝ) (κ : Fin 3 → ℝ) (xbar : Fin n → ℝ) (μ : ℝ),
      Module.finrank ℝ N.stoichiometricSubspace = 2 →
      (∀ i j, stoichMatrix N i j = Γt i 0 * stoichMatrix N c j + Γt i 1 * stoichMatrix N d j) →
      (Γt c 0 = 1 ∧ Γt c 1 = 0 ∧ Γt d 0 = 0 ∧ Γt d 1 = 1) →
      u = crossProduct (fun j => stoichMatrix N c j) (fun j => stoichMatrix N d j) →
      ((∀ j, 0 < u j) ∨ (∀ j, u j < 0)) →
      LinearMap.ker (stoichMatrix N).mulVecLin = Submodule.span ℝ {u} →
      (∀ j, 0 < κ j) →
      (∀ i, 0 < xbar i) →
      μ ≠ 0 →
      (∀ j, κ j * ∏ i, xbar i ^ N.src j i = μ * u j) →
      DifferentiableAt ℝ (N.massActionField κ) xbar →
      (∀ v ∈ N.stoichiometricSubspace,
        fderiv ℝ (N.massActionField κ) xbar v ∈ N.stoichiometricSubspace) →
      reducedJacobianDet N κ xbar =
        μ * |μ| * |u 0 * u 1 * u 2| *
          ∑ i, ∑ j, if i < j then
            minor2 Γt i j / (xbar i * xbar j) *
              oneDotCross (fun r => (N.src r i : ℝ)) (fun r => (N.src r j : ℝ))
          else 0) ∧
    (∀ (N : ReactionNetwork (Fin 2) (Fin 3)) (u : Fin 3 → ℝ) (κ : Fin 3 → ℝ),
      Module.finrank ℝ N.stoichiometricSubspace = 2 →
      u = crossProduct (fun j => stoichMatrix N 0 j) (fun j => stoichMatrix N 1 j) →
      ((∀ j, 0 < u j) ∨ (∀ j, u j < 0)) →
      LinearMap.ker (stoichMatrix N).mulVecLin = Submodule.span ℝ {u} →
      (∀ j, 0 < κ j) →
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ N.src j i = μ * u j) →
        DifferentiableAt ℝ (N.massActionField κ) xbar →
        LinearMap.det (fderiv ℝ (N.massActionField κ) xbar).toLinearMap =
          μ * |μ| * |u 0 * u 1 * u 2| / (xbar 0 * xbar 1) *
            oneDotCross (fun r => (N.src r 0 : ℝ)) (fun r => (N.src r 1 : ℝ))) ∧
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ N.src j i = μ * u j) →
        DifferentiableAt ℝ (N.massActionField κ) xbar →
        (LinearMap.det (fderiv ℝ (N.massActionField κ) xbar).toLinearMap ≠ 0 →
          triangleDet (fun j i => (N.src j i : ℝ)) ≠ 0)) ∧
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ N.src j i = μ * u j) →
        DifferentiableAt ℝ (N.massActionField κ) xbar →
        (0 < LinearMap.det (fderiv ℝ (N.massActionField κ) xbar).toLinearMap ↔
          SameOrientation (fun j i => stoichMatrix N i j) (fun j i => (N.src j i : ℝ)))) ∧
      (OppositeOrientation (fun j i => stoichMatrix N i j) (fun j i => (N.src j i : ℝ)) →
        (∀ (xbar : Fin 2 → ℝ),
          (∀ i, 0 < xbar i) →
          N.massActionField κ xbar = 0 →
          DifferentiableAt ℝ (N.massActionField κ) xbar →
          LinearMap.det (fderiv ℝ (N.massActionField κ) xbar).toLinearMap < 0) ∧
        ¬ HasNonnegPeriodicOrbit (N.massActionField κ)))

/-- **Saddles rule out periodic orbits in rank-two mass-action networks.** Let `N` be a
mass-action network with nonnegative-integer source and product complexes, any number of
reactions, a stoichiometric subspace of dimension two, no trivial species (every row of the
stoichiometric matrix is nonzero) and positive rate constants `κ`. If the reduced Jacobian
determinant is negative at every positive equilibrium, so that every positive equilibrium is a
saddle, then the system has no periodic orbit in the closed nonnegative orthant.

Source: M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic
mass-action systems", Studies in Applied Mathematics (2024), Section 3.1,
https://doi.org/10.1111/sapm.12639. -/
public theorem_wanted rankTwo_saddles_noNonnegPeriodicOrbit :
    ∀ (n m : ℕ) (N : ReactionNetwork (Fin n) (Fin m)) (κ : Fin m → ℝ),
      Module.finrank ℝ N.stoichiometricSubspace = 2 →
      (∀ i, ∃ j, stoichMatrix N i j ≠ 0) →
      (∀ j, 0 < κ j) →
      (∀ (xbar : Fin n → ℝ),
        (∀ i, 0 < xbar i) →
        N.massActionField κ xbar = 0 →
        DifferentiableAt ℝ (N.massActionField κ) xbar →
        reducedJacobianDet N κ xbar < 0) →
      ¬ HasNonnegPeriodicOrbit (N.massActionField κ)

end WantedExt.Biology.ThreeReactionJacobianOrientationWanted
