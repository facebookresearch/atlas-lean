/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhyslibExt.Mechanics.RigidMotionPorts

/-!
# Poinsot's construction for a torque-free rigid body

The body angular momentum, the rotational energy in angular-velocity and angular-momentum
coordinates, the momentum sphere and energy ellipsoid, their intersection (the momentum polhode)
and its angular-velocity preimage, the torque-free Euler vector field in momentum coordinates,
the critical planar sections and their great-circle parametrization, the principal-axis
equilibria and the four regions around them, and the conservation of energy and squared momentum
under the torque-free Euler equations.

## Main definitions

- `momentum`, `energy`, `momentumEnergy`: body angular momentum and rotational energy.
- `momentumSphere`, `energyEllipsoid`, `momentumPolhode`, `poinsotPolhode`: the polhode sets.
- `momentumField`: the torque-free Euler vector field in momentum coordinates.
- `separatrix`, `separatrixCurve`, `axis`, `axisPoint`, `region`, `encircles`: the phase
  portrait on the momentum sphere.

## Main result

- `conserved_of_euler`: energy and squared momentum are conserved by the torque-free Euler
  equations.
-/

@[expose] public section

open scoped Matrix Topology
open Time

namespace Mechanics.Poinsot

/-- Body angular momentum in principal axes. -/
def momentum (J : Fin 3 → ℝ) (ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Matrix.diagonal J *ᵥ ω

/-- Rotational kinetic energy in angular-velocity coordinates. -/
noncomputable def energy (J : Fin 3 → ℝ) (ω : Fin 3 → ℝ) : ℝ :=
  (ω ⬝ᵥ momentum J ω) / 2

/-- Rotational kinetic energy in angular-momentum coordinates. -/
noncomputable def momentumEnergy (J : Fin 3 → ℝ) (L : Fin 3 → ℝ) : ℝ :=
  (∑ i, L i ^ 2 / J i) / 2

/-- The angular-momentum sphere, using the Euclidean dot product. -/
def momentumSphere (r : ℝ) : Set (Fin 3 → ℝ) :=
  {L | L ⬝ᵥ L = r ^ 2}

/-- The rotational energy ellipsoid in angular-momentum coordinates. -/
noncomputable def energyEllipsoid (J : Fin 3 → ℝ) (T : ℝ) : Set (Fin 3 → ℝ) :=
  {L | ∑ i, L i ^ 2 / J i = 2 * T}

/-- The momentum polhode is the intersection of the momentum sphere and energy ellipsoid. -/
noncomputable def momentumPolhode (J : Fin 3 → ℝ) (r T : ℝ) : Set (Fin 3 → ℝ) :=
  momentumSphere r ∩ energyEllipsoid J T

/-- The Poinsot polhode in angular-velocity space. -/
noncomputable def poinsotPolhode (J : Fin 3 → ℝ) (r T : ℝ) : Set (Fin 3 → ℝ) :=
  momentum J ⁻¹' momentumPolhode J r T

/-- The autonomous torque-free Euler vector field in body angular-momentum coordinates. -/
noncomputable def momentumField (J : Fin 3 → ℝ) (L : Fin 3 → ℝ) : Fin 3 → ℝ :=
  L ⨯₃ (fun i => L i / J i)

/-- A sign indexed by the two-element type. -/
def sign (s : Fin 2) : ℝ := if s = 0 then 1 else -1

/-- For `s : Fin 2`, the points `L` of the momentum sphere of radius `r` with
`√(1/J 0 - 1/J 1) * L 0 = σ * √(1/J 1 - 1/J 2) * L 2`, where `σ = 1` for `s = 0` and `σ = -1` for
`s = 1`. -/
noncomputable def separatrix (J : Fin 3 → ℝ) (r : ℝ) (s : Fin 2) :
    Set (Fin 3 → ℝ) :=
  {L | L ∈ momentumSphere r ∧
    Real.sqrt (1 / J 0 - 1 / J 1) * L 0 =
      sign s * Real.sqrt (1 / J 1 - 1 / J 2) * L 2}

/-- A great-circle parametrization of a critical momentum section. -/
noncomputable def separatrixCurve (J : Fin 3 → ℝ) (r : ℝ) (s : Fin 2)
    (θ : ℝ) : Fin 3 → ℝ :=
  let a := 1 / J 0 - 1 / J 1
  let b := 1 / J 1 - 1 / J 2
  ![r * Real.sqrt (b / (a + b)) * Real.cos θ, r * Real.sin θ,
    sign s * r * Real.sqrt (a / (a + b)) * Real.cos θ]

/-- The minor and major principal axes, respectively. -/
def axis (a : Fin 2) : Fin 3 := if a = 0 then 0 else 2

/-- The signed principal-axis equilibrium on the momentum sphere. -/
def axisPoint (r : ℝ) (a s : Fin 2) : Fin 3 → ℝ :=
  Pi.single (axis a) (sign s * r)

/-- The four regions on either side of the critical energy, with a chosen axis sign. -/
noncomputable def region (J : Fin 3 → ℝ) (r : ℝ) (a s : Fin 2) :
    Set (Fin 3 → ℝ) :=
  {L | L ∈ momentumSphere r ∧ 0 < sign s * L (axis a) ∧
    if a = 0 then r ^ 2 / (2 * J 1) < momentumEnergy J L
    else momentumEnergy J L < r ^ 2 / (2 * J 1)}

/-- A polhode component encircles an axis if its transverse projection meets each positive ray
exactly once. -/
noncomputable def encircles (J : Fin 3 → ℝ) (r T : ℝ) (L : Fin 3 → ℝ)
    (a : Fin 2) : Prop :=
  ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
    ∃! p : Fin 3 → ℝ, p ∈ connectedComponentIn (momentumPolhode J r T) L ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        p (if a = 0 then 1 else 0) = ρ * x ∧
        p (if a = 0 then 2 else 1) = ρ * y

/-- For a three-dimensional `RigidBodyMotion` with centre of mass at the origin and orientation
entries `C²` on an open preconnected time set `U`, whose body angular velocity satisfies the
torque-free Euler equations `I ω̇ + ω × (I ω) = 0` on `U`, with `I` the inertia tensor about the
centre of mass: the rotational kinetic energy and the squared Euclidean norm of the body angular
momentum `I ω` take the same values at any two times of `U`. -/
theorem conserved_of_euler (M : RigidBodyMotion 3) (U : Set Time)
    (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hR : ∀ i j, ContDiffOn ℝ 2 (fun t => (M.orientation t).1 i j) U)
    (hc : M.centerOfMass = 0)
    (hEuler : ∀ t ∈ U,
      M.inertiaTensorAbout M.centerOfMass *ᵥ ∂ₜ M.bodyAngularVelocity t +
        M.bodyAngularVelocity t ⨯₃
          (M.inertiaTensorAbout M.centerOfMass *ᵥ M.bodyAngularVelocity t) = 0)
    (s t : Time) (hs : s ∈ U) (ht : t ∈ U) :
    M.toRigidBody.rotationalKineticEnergy (M.bodyAngularVelocity s) =
        M.toRigidBody.rotationalKineticEnergy (M.bodyAngularVelocity t) ∧
      (M.inertiaTensorAbout M.centerOfMass *ᵥ M.bodyAngularVelocity s) ⬝ᵥ
          (M.inertiaTensorAbout M.centerOfMass *ᵥ M.bodyAngularVelocity s) =
        (M.inertiaTensorAbout M.centerOfMass *ᵥ M.bodyAngularVelocity t) ⬝ᵥ
          (M.inertiaTensorAbout M.centerOfMass *ᵥ M.bodyAngularVelocity t) := by
  have hfree : ∀ u ∈ U, ∂ₜ (Mechanics.RigidMotionPorts.comAngularMomentum M) u = 0 := by
    intro u hu
    apply (Mechanics.RigidMotionPorts.deriv_comAngularMomentum_eq_iff_euler
      M hU hR hc hu 0).mpr
    simpa only [Units.EngineeringFrames.inertialToBodyVec, Matrix.mulVec_zero] using hEuler u hu
  exact Mechanics.RigidMotionPorts.torqueFree_conserved M hU hconnected hR hc hfree hs ht

end Mechanics.Poinsot
