/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Vascular branching and pulsatile flow

Formal target statements for two foundational theorems of cardiovascular fluid mechanics:

1. **Murray's law of optimal vascular branching (1926):** minimizing the combined Poiseuille
   viscous pumping power and metabolic blood-volume maintenance cost of a cylindrical vessel yields
   the unique optimal radius scaling $Q = \frac{\pi}{4}\sqrt{b/\mu}\,r^3$, the bifurcation cube
   law $r_0^3 = r_1^3 + r_2^3$ under volumetric flow conservation, and Murray's optimal planar
   branching angle formulas at a local minimum of total vessel cost.
2. **Womersley's exact oscillatory arterial blood flow theorem (1955):** the complex Bessel-function
   profile parameterized by the Womersley number $\alpha = R\sqrt{\omega/\nu}$ uniquely solves the
   axisymmetric pulsatile Navier–Stokes radial ODE among solutions continuous on $[0, R]$ with
   no-slip boundary condition, integrates to Womersley's closed-form volumetric flow, and converges
   to parabolic Poiseuille flow as $\omega \to 0^+$.

Sources:
- C. D. Murray, *The physiological principle of minimum work. I. The vascular system and the cost of
  blood volume*, Proc. Natl. Acad. Sci. USA 12 (1926), 207–214.
- C. D. Murray, *The physiological principle of minimum work applied to the angle of branching of
  arteries*, J. Gen. Physiol. 9 (1926), 835–841.
- J. R. Womersley, *Method for the calculation of velocity, rate of flow and viscous drag in
  arteries when the pressure gradient is known*, J. Physiol. 127 (1955), 553–563.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.VascularBranchingPulsatileFlowWanted

/-! ## Murray's law of optimal vascular branching -/

/-- Total power cost of maintaining laminar Poiseuille flow of volumetric rate `Q` in a cylindrical
vessel of length `L` and radius `r`, with blood dynamic viscosity `μ` and metabolic volume-cost
constant `b`: the sum of viscous dissipation `8 μ L Q^2 / (π r^4)` and metabolic maintenance power
`b π r^2 L` (Murray 1926). -/
noncomputable def vascularPower (μ b L Q r : ℝ) : ℝ :=
  8 * μ * L * Q ^ 2 / (Real.pi * r ^ 4) + b * Real.pi * r ^ 2 * L

/-- The Murray-optimal radius formula `r* = (16 μ Q^2 / (π^2 b))^(1/6)`. For `μ, b, L, Q > 0`, this
is the unique positive minimizer of `vascularPower μ b L Q` and satisfies
`Q = (π / 4) * √(b / μ) * (r*)^3` (Murray 1926). -/
noncomputable def murrayOptimalRadius (μ b Q : ℝ) : ℝ :=
  (16 * μ * Q ^ 2 / (Real.pi ^ 2 * b)) ^ ((1 : ℝ) / 6)

/-- **Murray's optimal vessel-radius and cube-law theorem** (Murray 1926, PNAS 12, 207–214).
For a cylindrical vessel of length `L > 0`, dynamic viscosity `μ > 0`, metabolic volume-cost
coefficient `b > 0`, and volumetric flow `Q > 0`:

1. `r* = murrayOptimalRadius μ b Q` is strictly positive and is the unique global minimizer of
   `vascularPower μ b L Q` over `(0, ∞)`.
2. At `r*`, volumetric flow scales with the cube of radius:
   `Q = (Real.pi / 4) * Real.sqrt (b / μ) * (r*) ^ 3`.
3. (Cube law at a bifurcation) If a parent vessel carrying flow `Q₀` bifurcates into two daughter
   vessels carrying flows `Q₁ > 0` and `Q₂ > 0` with flow conservation `Q₀ = Q₁ + Q₂`, all with the
   same `μ > 0` and `b > 0`, then their Murray-optimal radii `rᵢ = murrayOptimalRadius μ b Qᵢ`
   satisfy `r₀ ^ 3 = r₁ ^ 3 + r₂ ^ 3`. -/
theorem_wanted murray_optimal_radius_and_cube_law
    (μ b L Q : ℝ) (hμ : 0 < μ) (hb : 0 < b) (hL : 0 < L) (hQ : 0 < Q) :
    let rStar := murrayOptimalRadius μ b Q
    0 < rStar ∧
    (∀ r : ℝ, 0 < r → vascularPower μ b L Q rStar ≤ vascularPower μ b L Q r) ∧
    (∀ r : ℝ, 0 < r → vascularPower μ b L Q r = vascularPower μ b L Q rStar → r = rStar) ∧
    Q = (Real.pi / 4) * Real.sqrt (b / μ) * rStar ^ 3 ∧
    ∀ Q₀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → Q₀ = Q₁ + Q₂ →
      (murrayOptimalRadius μ b Q₀) ^ 3 =
        (murrayOptimalRadius μ b Q₁) ^ 3 + (murrayOptimalRadius μ b Q₂) ^ 3

/-- Cost per unit length `c(r) = (3 / 2) b π r^2` of a Murray-optimal vessel of radius `r > 0`
carrying optimal flow `Q = (π / 4) √(b / μ) r^3`, obtained as the sum of the viscous cost
`(1 / 2) b π r^2` and the metabolic cost `b π r^2` (Murray 1926, J. Gen. Physiol. 9, 835–841). -/
noncomputable def murrayUnitLengthCost (b r : ℝ) : ℝ :=
  3 / 2 * b * Real.pi * r ^ 2

/-- **Murray's optimal arterial branching angle theorem** (Murray 1926, J. Gen. Physiol. 9,
835–841). Consider a planar vascular bifurcation joining three fixed terminal points
`p : Fin 3 → EuclideanSpace ℝ (Fin 2)` at a junction `x : EuclideanSpace ℝ (Fin 2)` distinct from
every `p i`, where the parent vessel (`i = 0`) and two daughter vessels (`i = 1, 2`) have positive
radii `r : Fin 3 → ℝ` satisfying Murray's cube law `r 0 ^ 3 = r 1 ^ 3 + r 2 ^ 3` and carry
unit-length cost `murrayUnitLengthCost b (r i)` with `b > 0`. If `x` is a local minimizer of the
total bifurcation cost `y ↦ ∑ i : Fin 3, murrayUnitLengthCost b (r i) * dist y (p i)`, then:

1. (Force balance) The weighted unit direction vectors satisfy
   `∑ i : Fin 3, (r i ^ 2) • (‖p i - x‖⁻¹ • (p i - x)) = 0`.
2. (Optimal branching angle cosines) The angles between the parent continuation `x - p 0` and the
   daughter directions `p 1 - x`, `p 2 - x`, and the inter-daughter angle between `p 1 - x` and
   `p 2 - x`, satisfy
   - `cos ∠(x - p 0, p 1 - x) = (r 0 ^ 4 + r 1 ^ 4 - r 2 ^ 4) / (2 * r 0 ^ 2 * r 1 ^ 2)`,
   - `cos ∠(x - p 0, p 2 - x) = (r 0 ^ 4 + r 2 ^ 4 - r 1 ^ 4) / (2 * r 0 ^ 2 * r 2 ^ 2)`,
   - `cos ∠(p 1 - x, p 2 - x) = (r 0 ^ 4 - r 1 ^ 4 - r 2 ^ 4) / (2 * r 1 ^ 2 * r 2 ^ 2)`.
3. (Strict non-degeneracy from the cube law) The squared radii satisfy the strict triangle
   inequality `r 0 ^ 2 < r 1 ^ 2 + r 2 ^ 2`, and each of the three cosine values above lies
   strictly inside `(-1, 1)`. -/
theorem_wanted murray_optimal_branching_angles
    (b : ℝ) (hb : 0 < b) (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i)
    (hcube : r 0 ^ 3 = r 1 ^ 3 + r 2 ^ 3)
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (hsep : ∀ i, x ≠ p i)
    (hmin : IsLocalMin (fun y => ∑ i : Fin 3, murrayUnitLengthCost b (r i) * dist y (p i)) x) :
    (∑ i : Fin 3, (r i ^ 2) • (‖p i - x‖⁻¹ • (p i - x))) = 0 ∧
    Real.cos (InnerProductGeometry.angle (x - p 0) (p 1 - x)) =
      (r 0 ^ 4 + r 1 ^ 4 - r 2 ^ 4) / (2 * r 0 ^ 2 * r 1 ^ 2) ∧
    Real.cos (InnerProductGeometry.angle (x - p 0) (p 2 - x)) =
      (r 0 ^ 4 + r 2 ^ 4 - r 1 ^ 4) / (2 * r 0 ^ 2 * r 2 ^ 2) ∧
    Real.cos (InnerProductGeometry.angle (p 1 - x) (p 2 - x)) =
      (r 0 ^ 4 - r 1 ^ 4 - r 2 ^ 4) / (2 * r 1 ^ 2 * r 2 ^ 2) ∧
    r 0 ^ 2 < r 1 ^ 2 + r 2 ^ 2 ∧
    |(r 0 ^ 4 + r 1 ^ 4 - r 2 ^ 4) / (2 * r 0 ^ 2 * r 1 ^ 2)| < 1 ∧
    |(r 0 ^ 4 + r 2 ^ 4 - r 1 ^ 4) / (2 * r 0 ^ 2 * r 2 ^ 2)| < 1 ∧
    |(r 0 ^ 4 - r 1 ^ 4 - r 2 ^ 4) / (2 * r 1 ^ 2 * r 2 ^ 2)| < 1

/-! ## Womersley's exact oscillatory arterial blood flow theorem -/

/-- The dimensionless Womersley number `α = R * √(ω / ν)` of pulsatile flow of angular frequency
`ω` in a circular artery of radius `R` carrying fluid of kinematic viscosity `ν = μ / ρ`
(Womersley 1955). -/
noncomputable def womersleyNumber (R ω ν : ℝ) : ℝ :=
  R * Real.sqrt (ω / ν)

/-- The complex phase factor `i^(3/2) = (-1 + i) / √2`, satisfying `(i^(3/2))^2 = -i`, used in
Womersley's Bessel-function argument `i^(3/2) α`. -/
noncomputable def womersleyPhase : ℂ :=
  ((-1 : ℂ) + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)

/-- Womersley's complex axial velocity amplitude `û(r)` in a rigid circular artery of radius `R`
driven by oscillatory pressure gradient `-∂z p = A e^(i ω t)` with density `ρ` and dynamic
viscosity `μ` (kinematic viscosity `ν = μ / ρ`), expressed via the Bessel function of the first
kind `MetaMathlibExt.besselJ 0` as
`û(r) = (A / (i ω ρ)) * (1 - J₀(i^(3/2) α r / R) / J₀(i^(3/2) α))` (Womersley 1955). -/
noncomputable def womersleyVelocity (R A ω ρ μ r : ℝ) : ℂ :=
  let α : ℂ := ((womersleyNumber R ω (μ / ρ) : ℝ) : ℂ)
  ((A : ℂ) / (Complex.I * (ω : ℂ) * (ρ : ℂ))) *
    (1 - MetaMathlibExt.besselJ 0 (womersleyPhase * α * ((r / R : ℝ) : ℂ)) /
      MetaMathlibExt.besselJ 0 (womersleyPhase * α))

/-- Womersley's complex volumetric flow amplitude `Q̂`:
`Q̂ = (π R^2 A / (i ω ρ)) * (1 - 2 J₁(i^(3/2) α) / (i^(3/2) α J₀(i^(3/2) α)))`,
where `J₀` and `J₁` are `MetaMathlibExt.besselJ 0` and `MetaMathlibExt.besselJ 1`
(Womersley 1955). -/
noncomputable def womersleyFlow (R A ω ρ μ : ℝ) : ℂ :=
  let α : ℂ := ((womersleyNumber R ω (μ / ρ) : ℝ) : ℂ)
  let z : ℂ := womersleyPhase * α
  (((Real.pi * R ^ 2 * A : ℝ) : ℂ) / (Complex.I * (ω : ℂ) * (ρ : ℂ))) *
    (1 - 2 * MetaMathlibExt.besselJ 1 z / (z * MetaMathlibExt.besselJ 0 z))

/-- **Womersley's exact oscillatory arterial blood flow theorem** (Womersley 1955, J. Physiol. 127,
553–563). Let `R > 0` be the radius of a rigid circular artery, `ρ > 0` the fluid density,
`μ > 0` the dynamic viscosity (kinematic viscosity `ν = μ / ρ`), and `A ∈ ℝ` the pressure-gradient
amplitude. Then:

1. (Nonvanishing denominator) `MetaMathlibExt.besselJ 0 (womersleyPhase * α) ≠ 0` for every real
   `α > 0`.
2. For every angular frequency `ω > 0`, letting `u(r) = womersleyVelocity R A ω ρ μ r`:
   - `u` is continuous on `[0, R]`, satisfies the no-slip boundary condition `u R = 0`, and has
     zero centerline radial derivative `HasDerivAt u 0 0`;
   - for every `r ∈ (0, R)`, `u` is twice differentiable at `r` and satisfies the axisymmetric
     pulsatile Navier–Stokes radial ODE
     `deriv (deriv u) r + (1 / r) * deriv u r - (i ω / ν) * u r = -(A / μ)`;
   - (uniqueness) every function `v : ℝ → ℂ` continuous on `[0, R]` with `v R = 0` that is twice
     differentiable on `(0, R)` and solves the same radial ODE on `(0, R)` agrees with `u` on
     `[0, R]`;
   - (cross-sectional volumetric flow) `∫ r in (0 : ℝ)..R, (2 π r : ℂ) * u r =
     womersleyFlow R A ω ρ μ`.
3. (Quasi-steady Poiseuille limit) As `ω → 0⁺`, for every `r ∈ [0, R]` the velocity profile
   converges to the parabolic Poiseuille profile `((A / (4 μ)) * (R^2 - r^2) : ℂ)` and the
   volumetric flow converges to Poiseuille's law `((π R^4 A / (8 μ)) : ℂ)`. -/
theorem_wanted womersley_oscillatory_arterial_flow
    (R A ρ μ : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hμ : 0 < μ) :
    (∀ α : ℝ, 0 < α → MetaMathlibExt.besselJ 0 (womersleyPhase * (α : ℂ)) ≠ 0) ∧
    (∀ ω : ℝ, 0 < ω →
      let u : ℝ → ℂ := fun r => womersleyVelocity R A ω ρ μ r
      ContinuousOn u (Set.Icc 0 R) ∧
      u R = 0 ∧
      HasDerivAt u 0 0 ∧
      (∀ r : ℝ, 0 < r → r < R →
        DifferentiableAt ℝ u r ∧
        DifferentiableAt ℝ (deriv u) r ∧
        deriv (deriv u) r + ((1 / r : ℝ) : ℂ) * deriv u r -
          (Complex.I * (ω : ℂ) / ((μ / ρ : ℝ) : ℂ)) * u r = -((A / μ : ℝ) : ℂ)) ∧
      (∀ v : ℝ → ℂ, ContinuousOn v (Set.Icc 0 R) → v R = 0 →
        (∀ r : ℝ, 0 < r → r < R →
          DifferentiableAt ℝ v r ∧
          DifferentiableAt ℝ (deriv v) r ∧
          deriv (deriv v) r + ((1 / r : ℝ) : ℂ) * deriv v r -
            (Complex.I * (ω : ℂ) / ((μ / ρ : ℝ) : ℂ)) * v r = -((A / μ : ℝ) : ℂ)) →
        ∀ r : ℝ, 0 ≤ r → r ≤ R → v r = u r) ∧
      (∫ r in (0 : ℝ)..R, ((2 * Real.pi * r : ℝ) : ℂ) * u r) =
        womersleyFlow R A ω ρ μ) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ R →
      Tendsto (fun ω : ℝ => womersleyVelocity R A ω ρ μ r) (𝓝[>] 0)
        (𝓝 (((A / (4 * μ)) * (R ^ 2 - r ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun ω : ℝ => womersleyFlow R A ω ρ μ) (𝓝[>] 0)
      (𝓝 (((Real.pi * R ^ 4 * A / (8 * μ) : ℝ) : ℂ)))

end WantedExt.Biology.VascularBranchingPulsatileFlowWanted
