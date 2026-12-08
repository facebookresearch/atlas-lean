/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhyslibExt.Mechanics.RigidMotionPorts

@[expose] public section

open scoped Matrix Topology
open Time

namespace WantedExt.Physics

namespace Poinsot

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

/-- The two planar sections at the intermediate energy. -/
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

/-- The existing torque-free conservation law applies to the body form of Euler's equations. -/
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

end Poinsot

open Poinsot

/-- Poinsot's description of torque-free motion with `0 < I₁ ≤ I₂ ≤ I₃`: energy and Euclidean
squared momentum are nonnegative and conserved; momentum polhodes are sphere–ellipsoid
intersections, with sharp energy–momentum bounds and endpoint eigenspaces. In the strictly ordered
case the critical level is two great circles, whose angular-velocity preimages are ellipses,
meeting at the intermediate-axis equilibria; each open arc is a heteroclinic orbit joining them.
Their complement has four relatively open connected
regions around the signed minor and major axes. Every non-equilibrium polhode component in these
regions is a circle encircling its axis and the image of a nonconstant global periodic Euler
solution; every global solution through such a point is periodic with that same image.

Conservation is stated on an open preconnected time domain for a center-of-mass-centered
`RigidBodyMotion` with a `C²` orientation. Periodic solutions use real time on all of `ℝ`.
The planar critical sections are great circles in momentum space; the term separatrix ellipses
refers to their preimages in angular-velocity space. Encircling means that each positive ray in
the plane perpendicular to the relevant axis meets the projected component exactly once.

Sources: V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Chapter 6, §29,
https://doi.org/10.1007/978-1-4757-2063-1; F. L. Markley and J. L. Crassidis,
*Fundamentals of Spacecraft Attitude Determination and Control*, §3.3.3,
https://doi.org/10.1007/978-1-4939-0802-8. -/
theorem_wanted torqueFree_polhode (I₁ I₂ I₃ : ℝ)
    (hI₁ : 0 < I₁) (hI₁₂ : I₁ ≤ I₂) (hI₂₃ : I₂ ≤ I₃) :
    let J : Fin 3 → ℝ := ![I₁, I₂, I₃]
    (∀ ω : Fin 3 → ℝ,
      momentum J ω = ![I₁ * ω 0, I₂ * ω 1, I₃ * ω 2] ∧
      energy J ω = momentumEnergy J (momentum J ω) ∧
      energy J ω = ((momentum J ω) ⬝ᵥ
        ((Matrix.diagonal J)⁻¹ *ᵥ momentum J ω)) / 2 ∧
      0 ≤ energy J ω ∧ 0 ≤ (momentum J ω) ⬝ᵥ momentum J ω ∧
      (momentum J ω) ⬝ᵥ momentum J ω =
        I₁ ^ 2 * ω 0 ^ 2 + I₂ ^ 2 * ω 1 ^ 2 + I₃ ^ 2 * ω 2 ^ 2) ∧
    (∀ (M : RigidBodyMotion 3) (U : Set Time), IsOpen U → IsPreconnected U →
      (∀ i j, ContDiffOn ℝ 2 (fun t => (M.orientation t).1 i j) U) →
      M.centerOfMass = 0 →
      M.inertiaTensorAbout M.centerOfMass = Matrix.diagonal J →
      (∀ t ∈ U, Matrix.diagonal J *ᵥ ∂ₜ M.bodyAngularVelocity t +
        M.bodyAngularVelocity t ⨯₃ momentum J (M.bodyAngularVelocity t) = 0) →
      ∀ s ∈ U, ∀ t ∈ U,
        energy J (M.bodyAngularVelocity s) = energy J (M.bodyAngularVelocity t) ∧
        momentum J (M.bodyAngularVelocity s) ⬝ᵥ momentum J (M.bodyAngularVelocity s) =
          momentum J (M.bodyAngularVelocity t) ⬝ᵥ momentum J (M.bodyAngularVelocity t)) ∧
    (∀ r T : ℝ, 0 < r → 0 < T →
      (poinsotPolhode J r T =
        {ω | I₁ ^ 2 * ω 0 ^ 2 + I₂ ^ 2 * ω 1 ^ 2 + I₃ ^ 2 * ω 2 ^ 2 = r ^ 2 ∧
          I₁ * ω 0 ^ 2 + I₂ * ω 1 ^ 2 + I₃ * ω 2 ^ 2 = 2 * T}) ∧
      (∀ L : Fin 3 → ℝ, momentumEnergy J L =
        (L ⬝ᵥ ((Matrix.diagonal J)⁻¹ *ᵥ L)) / 2) ∧
      (∀ L : Fin 3 → ℝ, L ∈ momentumPolhode J r T ↔
        L ⬝ᵥ L = r ^ 2 ∧ L 0 ^ 2 / I₁ + L 1 ^ 2 / I₂ + L 2 ^ 2 / I₃ = 2 * T) ∧
      ((momentumPolhode J r T).Nonempty ↔
        r ^ 2 / (2 * I₃) ≤ T ∧ T ≤ r ^ 2 / (2 * I₁)) ∧
      (∀ L ∈ momentumPolhode J r T,
        (T = r ^ 2 / (2 * I₃) ↔
          L ∈ Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal J)) I₃) ∧
        (T = r ^ 2 / (2 * I₁) ↔
          L ∈ Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal J)) I₁))) ∧
    (I₁ < I₂ → I₂ < I₃ → ∀ r : ℝ, 0 < r →
      let critical := r ^ 2 / (2 * I₂)
      let P := momentumPolhode J r critical
      let outside := momentumSphere r \ P
      P = separatrix J r 0 ∪ separatrix J r 1 ∧
      (∀ s : Fin 2, Set.range (separatrixCurve J r s) = separatrix J r s ∧
        Nonempty (Circle ≃ₜ separatrix J r s) ∧
        poinsotPolhode J r critical ∩ (momentum J ⁻¹' separatrix J r s) =
          Set.range (fun θ : ℝ => fun i => separatrixCurve J r s θ i / J i)) ∧
      separatrix J r 0 ∩ separatrix J r 1 = {![0, r, 0], ![0, -r, 0]} ∧
      (∀ L ∈ P, momentumField J L = 0 ↔ L = ![0, r, 0] ∨ L = ![0, -r, 0]) ∧
      (∀ L ∈ P \ {![0, r, 0], ![0, -r, 0]},
        ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = L ∧
          IsIntegralCurve γ (fun _ => momentumField J) ∧
          Set.range γ = connectedComponentIn (P \ {![0, r, 0], ![0, -r, 0]}) L ∧
          ((Filter.Tendsto γ Filter.atBot (𝓝 ![0, r, 0]) ∧
            Filter.Tendsto γ Filter.atTop (𝓝 ![0, -r, 0])) ∨
           (Filter.Tendsto γ Filter.atBot (𝓝 ![0, -r, 0]) ∧
            Filter.Tendsto γ Filter.atTop (𝓝 ![0, r, 0])))) ∧
      (∀ a s : Fin 2,
        axisPoint r a s ∈ region J r a s ∧
        momentumField J (axisPoint r a s) = 0 ∧
        IsOpen ((Subtype.val : momentumSphere r → Fin 3 → ℝ) ⁻¹' region J r a s) ∧
        IsConnected (region J r a s) ∧
        ∀ L ∈ region J r a s, connectedComponentIn outside L = region J r a s) ∧
      (⋃ a : Fin 2, ⋃ s : Fin 2, region J r a s) = outside ∧
      (∀ a s a' s' : Fin 2, (a, s) ≠ (a', s') →
        Disjoint (region J r a s) (region J r a' s')) ∧
      (∀ (a s : Fin 2) (L : Fin 3 → ℝ), L ∈ region J r a s →
        L ≠ axisPoint r a s →
        let T := momentumEnergy J L
        let C := connectedComponentIn (momentumPolhode J r T) L
        IsCompact C ∧ C ⊆ region J r a s ∧ Nonempty (Circle ≃ₜ C) ∧
        encircles J r T L a ∧
        (∃ γ : ℝ → Fin 3 → ℝ, γ 0 = L ∧
          IsIntegralCurve γ (fun _ => momentumField J) ∧ Set.range γ = C) ∧
        (∀ γ : ℝ → Fin 3 → ℝ, γ 0 = L →
          IsIntegralCurve γ (fun _ => momentumField J) →
          Set.range γ = C ∧ ∃ p : ℝ, 0 < p ∧ Function.Periodic γ p)))

end WantedExt.Physics
