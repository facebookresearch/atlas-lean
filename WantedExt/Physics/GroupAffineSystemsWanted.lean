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

namespace GroupAffineSystems

variable {N : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin N) ℝ)} {U : Type u}

-- The underlying matrix of an element of a matrix group.
@[expose] public def mat (χ : G) : Matrix (Fin N) (Fin N) ℝ :=
  ((χ : Matrix.GeneralLinearGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)

-- Group affinity of the dynamics `f`, with values in the ambient matrix space: tangency by left
-- trivialization into `𝔤`, and Barrau and Bonnabel's condition (7).
@[expose] public def IsGroupAffine (𝔤 : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℝ))
    (f : U → G → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ (u : U) (χ : G), mat χ⁻¹ * f u χ ∈ 𝔤) ∧
    ∀ (u : U) (χ₁ χ₂ : G),
      f u (χ₁ * χ₂) = f u χ₁ * mat χ₂ + mat χ₁ * f u χ₂ - mat χ₁ * f u 1 * mat χ₂

-- `χ` solves `χ̇(t) = f (u t) (χ t)` (Barrau and Bonnabel's (4)), with the derivative taken
-- entrywise.
@[expose] public def IsSolution (f : U → G → Matrix (Fin N) (Fin N) ℝ) (u : ℝ → U)
    (χ : ℝ → G) : Prop :=
  ∀ (t : ℝ) (i j : Fin N), HasDerivAt (fun s => mat (χ s) i j) (f (u t) (χ t) i j) t

-- The left-invariant error `χ⁻¹ χhat` (Barrau and Bonnabel's (5)).
@[expose] public def leftError (χ χhat : G) : G := χ⁻¹ * χhat

-- The right-invariant error `χhat χ⁻¹` (Barrau and Bonnabel's (6)).
@[expose] public def rightError (χ χhat : G) : G := χhat * χ⁻¹

end GroupAffineSystems

open GroupAffineSystems

/-- **Group-affine systems on matrix Lie groups.** Let `G ⊆ GL(N, ℝ)` be a Lie group
modelled on `ℝᵈ`, with matrix Lie-algebra coordinates `Lξ` and a group exponential `expG`
whose underlying matrix is the matrix exponential (`h_exp`). With matrix arithmetic in the
ambient matrix space:

1. `IsGroupAffine 𝔤 f` holds when `χ⁻¹ * f u χ ∈ 𝔤` for every input `u` and state `χ` (the
   values of `f` are tangent to `G`, by left trivialization) and
   `f u (χ₁ * χ₂) = f u χ₁ * χ₂ + χ₁ * f u χ₂ - χ₁ * f u 1 * χ₂` for all `u`, `χ₁`, `χ₂`.
2. `IsSolution f u χ` holds when `χ̇(t) = f (u(t)) (χ(t))`, the derivative taken entrywise.
3. `leftError χ χhat = χ⁻¹ * χhat` and `rightError χ χhat = χhat * χ⁻¹`.

Then simultaneous left multiplication by any `Γ` preserves `leftError`, and simultaneous
right multiplication preserves `rightError`. If `f` is group affine and `χ`, `χhat` both
solve `χ̇ = f u χ` for the same input `u`, the errors evolve autonomously: the left error
`η = χ⁻¹ * χhat` solves `η̇ = f u η - f u 1 * η`, and the right error `η = χhat * χ⁻¹`
solves `η̇ = f u η - η * f u 1`.

Source: A. Barrau and S. Bonnabel, *The Invariant Extended Kalman Filter as a Stable
Observer*, IEEE Transactions on Automatic Control 62(4) (2017), 1797–1812,
<https://doi.org/10.1109/TAC.2016.2594085>, Section 2.2, equations (4)–(7) and Theorem 1,
equations (8) and (9) (arXiv:1410.1465v2, pp. 5–6). -/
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
    (∀ Γ χ χhat : G, leftError (Γ * χ) (Γ * χhat) = leftError χ χhat) ∧
    (∀ Γ χ χhat : G, rightError (χ * Γ) (χhat * Γ) = rightError χ χhat) ∧
    ∀ f : U → G → Matrix (Fin N) (Fin N) ℝ, IsGroupAffine 𝔤 f →
      ∀ (u : ℝ → U) (χ χhat : ℝ → G), IsSolution f u χ → IsSolution f u χhat →
        IsSolution (fun v η => f v η - f v 1 * mat η) u
            (fun t => leftError (χ t) (χhat t)) ∧
          IsSolution (fun v η => f v η - mat η * f v 1) u
            (fun t => rightError (χ t) (χhat t))

end WantedExt.Physics
