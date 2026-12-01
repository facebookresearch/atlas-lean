/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Darcy's law with intrinsic permeability and hydraulic head -/

namespace WantedExt.Physics

open Matrix

/-- Let a fluid of constant density `ρ > 0` and viscosity `μ > 0` flow through a porous medium with
constant symmetric positive semidefinite intrinsic permeability matrix `K`, under gravity `-g * e_z`
with `g > 0`, in `ℝ³` with the Euclidean structure and `e_z` the third unit vector. For a
differentiable pressure field `p`, the Darcy flux is
`q x = -(1 / μ) • K (∇p x + ρ * g • e_z)`, with `K` acting as the linear map `toEuclideanLin K`.
Then:

1. `q` dissipates: `⟪q x, ∇p x + ρ * g • e_z⟫ ≤ 0` at every point `x`;
2. for an isotropic medium `K = k • 1` with `k > 0`, the hydraulic head `h x = p x / (ρ * g) + x 2`,
   in the same length unit, gives `q x = -K_h • ∇h x` at every point, with hydraulic conductivity
   `K_h = k * ρ * g / μ`.

The transmissivity `T = K_h * b` of a homogeneous confined layer of thickness `b > 0` and the pore
velocity `q / φ`, defined for porosity `φ > 0`, are definitions and are not stated. Deriving
Darcy's law from pore-scale flow is outside this statement.

Source: A. Verruijt, *Soil Mechanics*, Delft University of Technology (2001), Chapter 6, Darcy's law
with intrinsic permeability and the groundwater head, Equations 6.7–6.9. -/
public theorem_wanted darcy_law_hydraulic_head {ρ μ g : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (hK : K.PosSemidef) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hp : Differentiable ℝ p) :
    let ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      -(1 / μ) • toEuclideanLin K (gradient p x + (ρ * g) • ez)
    (∀ x, inner ℝ (q x) (gradient p x + (ρ * g) • ez) ≤ 0) ∧
    ∀ k : ℝ, 0 < k → K = k • 1 →
      ∀ x, q x = -(k * ρ * g / μ) • gradient (fun y => p y / (ρ * g) + y 2) x

end WantedExt.Physics
