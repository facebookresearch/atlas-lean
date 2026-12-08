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

/-- **Group-affine dynamical systems on matrix Lie groups.** A continuous-time dynamical system
$\dot\chi_t = f_{u_t}(\chi_t)$ on a matrix
[Lie group](../../../Geometry/differential-topology/lie-group.md) $G$ (such as $\mathrm{SO}(3)$,
$\mathrm{SE}(3)$, or the extended pose group $\mathrm{SE}_k(3)$ of attitude, velocity, and
positions) is group-affine when $f_u(\chi_1\chi_2)$ decomposes affinely in
$f_u(\chi_1), f_u(\chi_2), f_u(I)$ for all $\chi_1, \chi_2 \in G$.

Let $G \subseteq \mathrm{GL}_N(\mathbb{R})$ be a matrix Lie group with identity $I$ and Lie algebra
$\mathfrak{g} \subseteq \mathbb{R}^{N \times N}$, and let
$\mathcal{L}_\xi : \mathbb{R}^d \to \mathfrak{g}$ denote a linear isomorphism mapping
$\xi \in \mathbb{R}^d$ to $\xi^\wedge \in \mathfrak{g}$ with matrix exponential
$\exp_G(\xi^\wedge) \in G$. Consider a control-driven system $\frac{d}{dt}\chi_t = f_{u_t}(\chi_t)$
on $G$.

1.  **Group-affine property.** The vector field $f_u$ is **group-affine** if
   $\chi^{-1}f_u(\chi)\in\mathfrak{g}$ for every input $u$ and every $\chi \in G$, and for every
   input $u$ and all $\chi_1, \chi_2 \in G$,

$$ f_u(\chi_1 \chi_2) = f_u(\chi_1)\chi_2 + \chi_1 f_u(\chi_2) - \chi_1 f_u(I)\chi_2. $$

2.  **Left- and right-invariant estimation errors.** Between a true trajectory $\chi_t \in G$ and an
   estimated trajectory $\hat\chi_t \in G$, the **left-invariant error** $\eta_t^L \in G$ and
   **right-invariant error** $\eta_t^R \in G$ are defined by

$$ \eta_t^L = \chi_t^{-1} \hat\chi_t, \qquad \eta_t^R = \hat\chi_t \chi_t^{-1}, $$

which are invariant under left (respectively right) multiplication of both $\chi_t$ and $\hat\chi_t$
by any constant group element $\Gamma \in G$.

Source: A. Barrau and S. Bonnabel, *The Invariant Extended Kalman Filter as a Stable Observer*, IEEE
Transactions on Automatic Control 62(4) (2017), 1797–1812,
[doi:10.1109/TAC.2016.2594085](https://doi.org/10.1109/TAC.2016.2594085), group-affine systems and
left/right invariant estimation errors. -/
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
