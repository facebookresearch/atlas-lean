/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The nonconvex minimum-fuel powered descent guidance problem

A powered descent vehicle (or a rendezvous terminal burn) in a uniform gravitational field
`g ∈ ℝ³` over a fixed horizon `[0, tf]`: position `r`, velocity `v` and mass `m > 0`, with net
thrust `T` and constant mass-depletion rate `α > 0`. The **nonconvex minimum-fuel powered descent
guidance (PDG) problem** maximizes the final mass `m(tf)` (equivalently minimizes propellant
consumption `m₀ - m(tf)`) subject to the variable-mass translational dynamics, a nonconvex
lower-and-upper-bounded thrust annulus and thrust-pointing cone, glide-slope, speed and dry-mass
state constraints, and fixed boundary conditions.

This page is the nonconvex problem itself (`IsOptimalSolution`), on top of which later pages
build the Açıkmeşe–Ploen lossless convexification. All norms here are the Euclidean norm on `ℝ³`,
written `Real.sqrt (x ⬝ᵥ x)` since the default norm on `Fin 3 → ℝ` is the sup norm, not the
Euclidean one. A trajectory's data (gravity, horizon, thrust limits, pointing and glide-slope
angles, speed and mass limits, boundary conditions) are bundled in `ProblemData`; `IsValidData`
collects the page's standing sign and range conditions on that data.

## Main definitions

* `ProblemData`: the fifteen constants of the problem (gravity, horizon, mass-depletion rate,
  thrust bounds, pointing direction and half-angle, glide-slope half-angle, speed and dry-mass
  limits, and the six boundary vectors/scalars).
* `IsValidData`: the page's sign and range conditions on `ProblemData`.
* `IsSolution`: `(r, v, m)` solves the variable-mass translational dynamics on `[0, tf]` under
  thrust `T`, as the Carathéodory integral equation (valid for a merely measurable, integrable
  right-hand side, matching the page's "a.e. on `[0, tf]`").
* `IsAdmissibleTrajectory`: `IsSolution` together with the thrust annulus, thrust-pointing cone,
  glide-slope, speed and dry-mass constraints at every time of `[0, tf]`, and the boundary
  conditions.
* `IsOptimalSolution`: an admissible trajectory, for valid data, whose final mass is at least
  that of every other admissible trajectory for the same data.

## References

B. Açıkmeşe and S. R. Ploen, *Convex programming approach to powered descent guidance for Mars
landing*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1353–1366,
<https://doi.org/10.2514/1.27553>, Section II (Problem formulation).
L. Blackmore, B. Açıkmeşe, and D. P. Scharf, *Minimum-landing-error powered-descent guidance for
Mars landing using convex optimization*, Journal of Guidance, Control, and Dynamics 33(4) (2010),
1161–1171, <https://doi.org/10.2514/1.47202>, Section II.
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix

namespace PhyslibExt.Mechanics.PoweredDescentGuidance

/-- **Problem data.** `g` is the uniform gravity field; `tf` the fixed horizon; `α` the constant
mass-depletion rate; `ρ1 ≤ ρ2` the lower and upper thrust-magnitude bounds; `nhat` the unit pointing
direction and `θmax` the thrust-pointing half-angle; `γgs` the glide-slope half-angle; `vmax` the
maximum speed; `mdry` the dry-mass floor and `m0` the initial mass; `r0, v0` the initial position
and velocity and `rf, vf` the final position and velocity.

Source: introduced here to bundle the problem's fifteen constants; none of its fields are
separately named on the page. -/
structure ProblemData where
  g : Fin 3 → ℝ
  tf : ℝ
  α : ℝ
  ρ1 : ℝ
  ρ2 : ℝ
  nhat : Fin 3 → ℝ
  θmax : ℝ
  γgs : ℝ
  vmax : ℝ
  mdry : ℝ
  m0 : ℝ
  r0 : Fin 3 → ℝ
  v0 : Fin 3 → ℝ
  rf : Fin 3 → ℝ
  vf : Fin 3 → ℝ

/-- **Valid problem data.** The horizon is positive, the mass-depletion rate is positive, the
thrust bounds are positive and ordered, the pointing direction is a unit vector, the
thrust-pointing half-angle lies in `(0, π]`, the glide-slope half-angle lies in `(0, π/2)`, the
speed bound is positive, and the dry-mass floor is positive and at most the initial mass.

Source: the page's "`t_f > 0`", "`α > 0`", "`0 < ρ1 ≤ ρ2`", "`nhat ∈ S²`, `θmax ∈ (0, π]`",
"`γgs ∈ (0, π/2)`", "`vmax > 0`" and "`0 < mdry ≤ m0`". -/
def IsValidData (data : ProblemData) : Prop :=
  0 < data.tf ∧ 0 < data.α ∧ 0 < data.ρ1 ∧ data.ρ1 ≤ data.ρ2 ∧
    data.nhat ⬝ᵥ data.nhat = 1 ∧ 0 < data.θmax ∧ data.θmax ≤ Real.pi ∧
    0 < data.γgs ∧ data.γgs < Real.pi / 2 ∧ 0 < data.vmax ∧
    0 < data.mdry ∧ data.mdry ≤ data.m0

/-- **Variable-mass translational dynamics, as a Carathéodory integral equation.** `(r, v, m)`
solves `ṙ = v`, `v̇ = g + T/m`, `ṁ = -α ‖T‖₂` on `[0, tf]` from `(r0, v0, m0)` under thrust `T`:
the three right-hand sides are integrable on `[0, tf]`, and position, velocity and mass equal
their initial value plus the integral of their rate, for every `t ∈ [0, tf]`. This is the
standard integral form of "a.e. on `[0, tf]`": it is equivalent to the differential form at every
point where the integrand is continuous, and remains meaningful when the thrust (and so the
right-hand sides) is only measurable.

Source: Açıkmeşe and Ploen, Section II, "`ṙ(t) = v(t)`, `v̇(t) = g + T(t)/m(t)`,
`ṁ(t) = -α ‖T(t)‖₂`" (item 1 of the problem formulation), introducing the equivalent integral
form here. -/
structure IsSolution (data : ProblemData) (r v : ℝ → Fin 3 → ℝ) (m : ℝ → ℝ)
    (T : ℝ → Fin 3 → ℝ) : Prop where
  integrable_v : IntervalIntegrable v volume 0 data.tf
  integrable_accel : IntervalIntegrable (fun s => data.g + (m s)⁻¹ • T s) volume 0 data.tf
  integrable_thrustNorm : IntervalIntegrable (fun s => Real.sqrt (T s ⬝ᵥ T s)) volume 0 data.tf
  r_eq : ∀ t ∈ Icc (0 : ℝ) data.tf, r t = data.r0 + ∫ s in (0 : ℝ)..t, v s
  v_eq : ∀ t ∈ Icc (0 : ℝ) data.tf,
    v t = data.v0 + ∫ s in (0 : ℝ)..t, (data.g + (m s)⁻¹ • T s)
  m_eq : ∀ t ∈ Icc (0 : ℝ) data.tf,
    m t = data.m0 - data.α * ∫ s in (0 : ℝ)..t, Real.sqrt (T s ⬝ᵥ T s)

/-- **Admissible trajectory.** `(r, v, m, T)` solves the translational dynamics
(`IsSolution`) and, at every time of `[0, tf]`: the thrust magnitude lies in the nonconvex
annulus `[ρ1, ρ2]`; the thrust-pointing cone `nhat ⬝ T ≥ ‖T‖₂ cos θmax` holds; the glide-slope cone
`‖E (r - rf)‖₂ ≤ cᵀ (r - rf)` holds, with the vertical axis `e₁` (coordinate `0`), horizontal
projection `E` onto coordinates `1, 2`, and slope vector `c = e₁ / tan γgs`; the speed is at most
`vmax`; and the mass is at least `mdry`. The boundary conditions `r(0) = r0`, `v(0) = v0`,
`m(0) = m0` follow from `IsSolution`'s integral equations at `t = 0`; the final conditions
`r(tf) = rf` and `v(tf) = vf` are separate hypotheses.

Source: Açıkmeşe and Ploen, Section II, items 2–3 of the problem formulation (the thrust annulus,
pointing cone, glide-slope cone, speed and dry-mass constraints) and the boundary conditions
`r(0) = r0, v(0) = v0, m(0) = m0, r(tf) = rf, v(tf) = vf`. -/
structure IsAdmissibleTrajectory (data : ProblemData) (r v : ℝ → Fin 3 → ℝ) (m : ℝ → ℝ)
    (T : ℝ → Fin 3 → ℝ) : Prop where
  isSolution : IsSolution data r v m T
  thrust_lower : ∀ t ∈ Icc (0 : ℝ) data.tf, data.ρ1 ≤ Real.sqrt (T t ⬝ᵥ T t)
  thrust_upper : ∀ t ∈ Icc (0 : ℝ) data.tf, Real.sqrt (T t ⬝ᵥ T t) ≤ data.ρ2
  pointing : ∀ t ∈ Icc (0 : ℝ) data.tf,
    Real.sqrt (T t ⬝ᵥ T t) * Real.cos data.θmax ≤ data.nhat ⬝ᵥ T t
  glideSlope : ∀ t ∈ Icc (0 : ℝ) data.tf,
    Real.sqrt ((r t - data.rf) 1 ^ 2 + (r t - data.rf) 2 ^ 2) ≤
      (r t - data.rf) 0 / Real.tan data.γgs
  speedBound : ∀ t ∈ Icc (0 : ℝ) data.tf, Real.sqrt (v t ⬝ᵥ v t) ≤ data.vmax
  dryMassFloor : ∀ t ∈ Icc (0 : ℝ) data.tf, data.mdry ≤ m t
  final_r : r data.tf = data.rf
  final_v : v data.tf = data.vf

/-- **The nonconvex minimum-fuel powered descent guidance problem.** `(r, v, m, T)` is an optimal
solution for valid data: it is admissible, and no admissible trajectory for the same data reaches
a strictly greater final mass. Maximizing `m(tf)` is equivalent to minimizing the propellant
consumption `m0 - m(tf)`, since `m0` is fixed by the data.

Source: Açıkmeşe and Ploen, Section II, "maximize `m(tf)`" subject to the problem's constraints
(the introductory statement of the problem). -/
def IsOptimalSolution (data : ProblemData) (r v : ℝ → Fin 3 → ℝ) (m : ℝ → ℝ)
    (T : ℝ → Fin 3 → ℝ) : Prop :=
  IsValidData data ∧ IsAdmissibleTrajectory data r v m T ∧
    ∀ r' v' m' T', IsAdmissibleTrajectory data r' v' m' T' → m' data.tf ≤ m data.tf

end PhyslibExt.Mechanics.PoweredDescentGuidance
