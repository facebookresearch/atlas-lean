/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

/-!
# Darcy's law with intrinsic permeability and hydraulic head

## i. Overview

Positive semidefinite permeability makes the Darcy flux oppose the driving force in the
inner-product sense. In the isotropic case, the driving force is proportional to the gradient
of hydraulic head.

## ii. Key results

- `WantedExt.Physics.darcy_law_hydraulic_head`: nonpositive dissipation and the isotropic
  hydraulic-head form.

## iii. References

- A. Verruijt, *Soil Mechanics*, Delft University of Technology (2001), Section 6.2.
-/

namespace WantedExt.Physics

open Matrix

/-- Let a fluid of constant density `ρ > 0` and viscosity `μ > 0` flow through a porous medium with
constant symmetric positive semidefinite intrinsic permeability matrix `K`, under gravity `-g • e_z`
with `g > 0`, in `ℝ³` with the Euclidean structure and `e_z` the third unit vector. For a
differentiable pressure field `p`, the Darcy flux is
`q x = -(1 / μ) • K (∇p x + (ρ * g) • e_z)`, with `K` acting as the linear map `toEuclideanLin K`.
Then:

1. `q` dissipates: `⟪q x, ∇p x + (ρ * g) • e_z⟫ ≤ 0` at every point `x`;
2. for an isotropic medium `K = k • 1` with `k > 0`, the hydraulic head `h x = p x / (ρ * g) + x 2`,
   in the same length unit, gives `q x = -K_h • ∇h x` at every point, with hydraulic conductivity
   `K_h = k * ρ * g / μ`.

The transmissivity `T = K_h * b` of a homogeneous confined layer of thickness `b > 0` and the pore
velocity `φ⁻¹ • q`, defined for porosity `φ > 0`, are definitions and are not stated. Deriving
Darcy's law from pore-scale flow is outside this statement.

Sources: A. Verruijt, *Soil Mechanics*, Delft University of Technology (2001), Chapter 6,
Section 6.2, Eqs. (6.7)–(6.11), pp. 41–42, for the isotropic law with gravity and the head form
`q = -K_h • ∇h`, where Verruijt writes `k` for the hydraulic conductivity `K_h`; K.-A. Lie,
*An Introduction to Reservoir Simulation Using MATLAB/GNU Octave*, Cambridge University Press
(2019), Section 2.4, p. 37, which says that a permeability tensor must be symmetric (Onsager) and
positive definite so that the flow component along the pressure drop has the sign of the drop. The
semidefinite generalization and the dissipation inequality, item 1, are the page's own consequence
of that sign condition and are not stated in either book. -/
public theorem darcy_law_hydraulic_head {ρ μ g : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (hK : K.PosSemidef) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hp : Differentiable ℝ p) :
    let ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      -(1 / μ) • toEuclideanLin K (gradient p x + (ρ * g) • ez)
    (∀ x, inner ℝ (q x) (gradient p x + (ρ * g) • ez) ≤ 0) ∧
    ∀ k : ℝ, 0 < k → K = k • 1 →
      ∀ x, q x = -(k * ρ * g / μ) • gradient (fun y => p y / (ρ * g) + y 2) x := by
  intro ez q
  constructor
  · intro x
    let v := gradient p x + (ρ * g) • ez
    have hv : 0 ≤ inner ℝ (toEuclideanLin K v) v := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      change 0 ≤ WithLp.ofLp (toLpLin 2 2 K v) ⬝ᵥ star (WithLp.ofLp v)
      rw [toLpLin_apply, dotProduct_comm]
      exact hK.dotProduct_mulVec_nonneg _
    change inner ℝ (-(1 / μ) • toEuclideanLin K v) v ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg zero_le_one hμ.le)) hv
  · intro k _ hk x
    have hez : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) ez =
        EuclideanSpace.proj 2 := by
      ext y
      rw [InnerProductSpace.toDual_apply_apply, show ez = EuclideanSpace.single 2 1 from rfl,
        EuclideanSpace.inner_single_left]
      simp
    have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 3) => p y / (ρ * g) + y 2) x =
        (ρ * g)⁻¹ • gradient p x + ez := by
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, hez]
      have hhead : (fun y : EuclideanSpace ℝ (Fin 3) => p y / (ρ * g) + y 2) =
          (ρ * g)⁻¹ • p + ⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) := by
        funext y
        change p y / (ρ * g) + y 2 = (ρ * g)⁻¹ * p y + y 2
        rw [div_eq_mul_inv, mul_comm (p y)]
      rw [hhead]
      exact ((hp x).hasGradientAt.hasFDerivAt.const_smul (ρ * g)⁻¹).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x))
    have hforce : gradient p x + (ρ * g) • ez =
        (ρ * g) • ((ρ * g)⁻¹ • gradient p x + ez) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ (mul_pos hρ hg).ne', one_smul]
    change -(1 / μ) • toEuclideanLin K (gradient p x + (ρ * g) • ez) = _
    rw [hgrad, hforce, hk]
    change -(1 / μ) • toLpLin 2 2 (k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      ((ρ * g) • ((ρ * g)⁻¹ • gradient p x + ez)) = _
    simp only [map_smul, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    congr 1
    ring

end WantedExt.Physics
