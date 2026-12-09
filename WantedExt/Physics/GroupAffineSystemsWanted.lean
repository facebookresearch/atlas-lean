/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.Mechanics.HomogeneousRigidMotions
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Group-affine systems and invariant estimation errors on matrix Lie groups -/

namespace WantedExt.Physics

open scoped ContDiff

attribute [local instance] LieRing.ofAssociativeRing

universe u

/-- **Group-affine systems on matrix Lie groups.** Let `G ⊆ GL(N, ℝ)` be a Lie group
modelled on `ℝᵈ`, with matrix Lie-algebra coordinates `Lξ` and a group exponential `expG`
whose underlying matrix is the matrix exponential (`h_exp`). There are a group-affinity
predicate, a controlled-trajectory predicate, and left/right estimation-error maps with:

1. `isGroupAffine f` exactly when `f` takes values in the tangent spaces of `G` and,
   for every input `u` and states `χ₁, χ₂`,
   `f u (χ₁ * χ₂) = f u χ₁ * χ₂ + χ₁ * f u χ₂ - χ₁ * f u 1 * χ₂`,
   with vector-field values and arithmetic in the ambient matrix space. Tangency is
   expressed by left trivialization: `χ⁻¹ * f u χ ∈ 𝔤`.
2. `isSolution f u χ` exactly when `χ̇(t) = f (u(t)) (χ(t))`. The derivative is stated
   entrywise, equivalently to the matrix derivative in finite dimension.
3. `leftError χ χhat = χ⁻¹ * χhat` and `rightError χ χhat = χhat * χ⁻¹`.
4. Simultaneous left multiplication by any constant `Γ` preserves `leftError`, and
   simultaneous right multiplication preserves `rightError`. These identities apply to
   arbitrary states, hence pointwise to arbitrary true and estimated trajectories,
   independently of group-affinity or the trajectory equation.

The supplied Lie-algebra coordinates and exponential are setup data; no error-dynamics
claim is made. For a model of rigid-motion matrices, see
`Domains.Physics.Mechanics.HomogeneousRigidMotions`.

Source: A. Barrau and S. Bonnabel, *The Invariant Extended Kalman Filter as a Stable
Observer*, IEEE Transactions on Automatic Control 62(4) (2017), 1797–1812,
<https://doi.org/10.1109/TAC.2016.2594085>. -/
public theorem_wanted groupAffineSystems_definitions (N d : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ))
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) ∞ G]
    (𝔤 : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℝ))
    (Lξ : (Fin d → ℝ) ≃ₗ[ℝ] 𝔤) (expG : 𝔤 → G)
    (h_exp : ∀ X : 𝔤,
      (((expG X : G) : Matrix.GeneralLinearGroup (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp (X : Matrix (Fin N) (Fin N) ℝ))
    (U : Type u) :
    let mat : G → Matrix (Fin N) (Fin N) ℝ :=
      fun χ => ((χ : Matrix.GeneralLinearGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
    ∃ (isGroupAffine : (U → G → Matrix (Fin N) (Fin N) ℝ) → Prop)
      (isSolution : (U → G → Matrix (Fin N) (Fin N) ℝ) → (ℝ → U) → (ℝ → G) → Prop)
      (leftError rightError : G → G → G),
      (∀ f : U → G → Matrix (Fin N) (Fin N) ℝ,
        isGroupAffine f ↔
          (∀ (u : U) (χ : G), mat χ⁻¹ * f u χ ∈ 𝔤) ∧
          (∀ (u : U) (χ₁ χ₂ : G),
            f u (χ₁ * χ₂) = f u χ₁ * mat χ₂ + mat χ₁ * f u χ₂ -
              mat χ₁ * f u 1 * mat χ₂)) ∧
      (∀ (f : U → G → Matrix (Fin N) (Fin N) ℝ) (u : ℝ → U) (χ : ℝ → G),
        isSolution f u χ ↔ ∀ (t : ℝ) (i j : Fin N),
          HasDerivAt (fun s => mat (χ s) i j) (f (u t) (χ t) i j) t) ∧
      (∀ χ χhat : G, leftError χ χhat = χ⁻¹ * χhat) ∧
      (∀ χ χhat : G, rightError χ χhat = χhat * χ⁻¹) ∧
      (∀ Γ χ χhat : G,
        leftError (Γ * χ) (Γ * χhat) = leftError χ χhat) ∧
      (∀ Γ χ χhat : G,
        rightError (χ * Γ) (χhat * Γ) = rightError χ χhat)

end WantedExt.Physics
