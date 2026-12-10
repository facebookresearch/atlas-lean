/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Higuchi moving-front models

These structures encode the planar and spherical pseudo-steady-state models as assumptions on
real-valued functions. They do not solve the moving-boundary equations. The spatial argument of a
concentration profile comes first. Derivatives at a release face and at the end of the time
interval are taken within the relevant closed interval.

The planar approximation presumes high loading relative to solubility, small particles relative to
slab thickness, and negligible swelling, dissolution of the matrix, and edge effects. These are
conditions for using the model, not numerical thresholds in its definition.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.Higuchi

/-- The planar Higuchi moving-front model. A non-swelling, non-eroding slab has positive
thickness, initial loading and diffusivity, with positive solubility below the initial loading.
The front starts at zero, is continuous through time zero, and is continuously differentiable at
positive times on the modeled interval. At positive times the front is strictly inside the slab,
the concentration is linear between the sink and the front, and the amount released per unit area
satisfies the depleted-zone mass balance and the outward Fick flux. No derivative is required at
time zero.

Source: S. Dash, P. N. Murthy, L. Nath and P. Chowdhury, “Kinetic modeling on drug release from
controlled drug delivery systems”, Acta Poloniae Pharmaceutica 67(3) (2010), 217–223, p. 219,
Higuchi model; C. Mircioiu et al., Pharmaceutics 11(3) (2019), 140,
https://doi.org/10.3390/pharmaceutics11030140, §3.1.2, with the distance measured from the sink. -/
structure PlanarModel where
  /-- Slab thickness. -/
  thickness : ℝ
  /-- Uniform initial mass per unit volume. -/
  loading : ℝ
  /-- Matrix solubility. -/
  solubility : ℝ
  /-- Constant diffusivity. -/
  diffusivity : ℝ
  /-- Right endpoint of the closed time interval. -/
  horizon : ℝ
  /-- Distance of the dissolution front from the sink face at zero. -/
  front : ℝ → ℝ
  /-- Dissolved concentration, as a function of position and then time. -/
  concentration : ℝ → ℝ → ℝ
  /-- Cumulative mass released per unit area. -/
  released : ℝ → ℝ
  /-- The slab has positive thickness. -/
  thickness_pos : 0 < thickness
  /-- Solubility is positive. -/
  solubility_pos : 0 < solubility
  /-- The initial loading exceeds solubility, so in particular it is positive. -/
  solubility_lt_loading : solubility < loading
  /-- Diffusivity is positive. -/
  diffusivity_pos : 0 < diffusivity
  /-- The closed time interval includes time zero. -/
  horizon_nonneg : 0 ≤ horizon
  /-- Initially the dissolution front is at the sink face. -/
  front_zero : front 0 = 0
  /-- The front is continuous including at time zero. -/
  front_continuous : ContinuousOn front (Set.Icc 0 horizon)
  /-- The front is continuously differentiable on the positive-time interval. -/
  front_contDiff : ContDiffOn ℝ 1 front (Set.Ioc 0 horizon)
  /-- At positive times the dissolution front lies strictly inside the slab. -/
  front_inside : ∀ t ∈ Set.Ioc 0 horizon, front t ∈ Set.Ioo 0 thickness
  /-- The depleted-zone profile rises linearly from zero at the sink to solubility at the front. -/
  linear_profile : ∀ t ∈ Set.Ioc 0 horizon, ∀ x ∈ Set.Icc 0 (front t),
    concentration x t = solubility * x / front t
  /-- No mass has been released at time zero. -/
  released_zero : released 0 = 0
  /-- Initial mass in the depleted zone minus the dissolved mass there equals the release. -/
  mass_balance : ∀ t ∈ Set.Ioc 0 horizon,
    released t = loading * front t - ∫ x in 0..front t, concentration x t
  /-- The same mass balance with the integral of the linear profile evaluated. -/
  linear_mass_balance : ∀ t ∈ Set.Ioc 0 horizon,
    released t = (loading - solubility / 2) * front t
  /-- The spatial slope is taken from inside the depleted zone at the sink face. -/
  sink_slope : ∀ t ∈ Set.Ioc 0 horizon,
    HasDerivWithinAt (fun x => concentration x t) (solubility / front t)
      (Set.Icc 0 (front t)) 0
  /-- The outward flux is diffusivity times the inward spatial slope at the sink. -/
  release_flux : ∀ t ∈ Set.Ioc 0 horizon,
    HasDerivWithinAt released (diffusivity * solubility / front t) (Set.Icc 0 horizon) t

/-- The spherical Higuchi moving-front model. A non-swelling sphere has positive radius, loading
and diffusivity, and solubility strictly between zero and the loading. The core radius starts at
the sphere radius, is continuous at zero, and is continuously differentiable at positive times,
when it is strictly between zero and the sphere radius. The harmonic shell profile has solubility
at the core and zero concentration at the outer sink. Remaining mass combines the core and shell
masses; its initial value is the total initial load, and the increase of released mass equals the
outward Fick flux across the outer sphere. The solubility-to-loading ratio is not an independent
parameter.

Source: C. Mircioiu et al., Pharmaceutics 11(3) (2019), 140,
https://doi.org/10.3390/pharmaceutics11030140, §3.1.3, Eq. (30); Y.-S. Lin and R.-Y. Tsay,
Pharmaceutics 12(6) (2020), 582, https://doi.org/10.3390/pharmaceutics12060582, §§2.1, 2.5,
for the spherical geometry, perfect sink and integrated shell mass. -/
structure SphericalModel where
  /-- Outer sphere radius. -/
  radius : ℝ
  /-- Uniform initial mass per unit volume. -/
  loading : ℝ
  /-- Matrix solubility. -/
  solubility : ℝ
  /-- Constant diffusivity. -/
  diffusivity : ℝ
  /-- Right endpoint of the closed time interval. -/
  horizon : ℝ
  /-- Radius of the undissolved core at each time. -/
  core : ℝ → ℝ
  /-- Dissolved concentration, as a function of radius and then time. -/
  concentration : ℝ → ℝ → ℝ
  /-- Total mass remaining in the core and the depleted shell. -/
  remaining : ℝ → ℝ
  /-- The sphere has positive radius. -/
  radius_pos : 0 < radius
  /-- Solubility is positive. -/
  solubility_pos : 0 < solubility
  /-- The initial loading exceeds solubility, so in particular it is positive. -/
  solubility_lt_loading : solubility < loading
  /-- Diffusivity is positive. -/
  diffusivity_pos : 0 < diffusivity
  /-- The closed time interval includes time zero. -/
  horizon_nonneg : 0 ≤ horizon
  /-- The undissolved core initially fills the sphere. -/
  core_zero : core 0 = radius
  /-- The core radius is continuous including at time zero. -/
  core_continuous : ContinuousOn core (Set.Icc 0 horizon)
  /-- The core radius is continuously differentiable on the positive-time interval. -/
  core_contDiff : ContDiffOn ℝ 1 core (Set.Ioc 0 horizon)
  /-- At positive times the depleted shell and the undissolved core both have positive width. -/
  core_inside : ∀ t ∈ Set.Ioc 0 horizon, core t ∈ Set.Ioo 0 radius
  /-- The depleted shell follows the radial harmonic profile. -/
  harmonic_profile : ∀ t ∈ Set.Ioc 0 horizon, ∀ r ∈ Set.Ioo (core t) radius,
    concentration r t = solubility * core t * (radius - r) / (r * (radius - core t))
  /-- The harmonic profile has the solubility value at the core and zero at the outer sink. -/
  boundary_values : ∀ t ∈ Set.Ioc 0 horizon,
    concentration (core t) t = solubility ∧ concentration radius t = 0
  /-- Initially all the drug is in the sphere at the uniform loading. -/
  remaining_zero : remaining 0 = (4 / 3) * Real.pi * radius ^ 3 * loading
  /-- The remaining mass is the uniform core mass plus the radial integral of dissolved mass. -/
  mass_balance : ∀ t ∈ Set.Ioc 0 horizon,
    remaining t = (4 / 3) * Real.pi * core t ^ 3 * loading +
      ∫ r in core t..radius, 4 * Real.pi * r ^ 2 * concentration r t
  /-- The derivative of released mass is minus outer surface area times diffusivity times the
  outward radial slope, with the slope taken from inside the shell. -/
  release_flux : ∀ t ∈ Set.Ioc 0 horizon, ∃ slope : ℝ,
    HasDerivWithinAt (fun r => concentration r t) slope (Set.Icc (core t) radius) radius ∧
    HasDerivWithinAt (fun s => remaining 0 - remaining s)
      (-(4 * Real.pi * radius ^ 2 * diffusivity) * slope) (Set.Icc 0 horizon) t

end Domains.Biology.Biochemistry.Higuchi
