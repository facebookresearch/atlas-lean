/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
public import PhyslibExt.FluidDynamics.PerfectGasPorts

open Filter Topology

namespace WantedExt.Physics

/-- **Prandtl relation and Rankine–Hugoniot adiabat across a normal shock.**
Let `γ > 1` and `R > 0` be the heat-capacity ratio and specific gas constant of a
calorically perfect gas. Let two distinct states `(ρ1, u1, p1, T1)` and
`(ρ2, u2, p2, T2)` have positive densities, pressures, absolute temperatures and
normal velocities, and satisfy `FluidDynamics.PerfectGasPorts.IsNormalShockJump`.
For a positive critical sonic speed `aStar`, assume
`(γ + 1) / (2 * (γ - 1)) * aStar ^ 2 = γ / (γ - 1) * (p1 / ρ1) + u1 ^ 2 / 2`
and the same equality with the downstream state.

The velocities are unequal and satisfy Prandtl's relation `u1 * u2 = aStar ^ 2`.
With actual sound speeds `sqrt (γ * R * Tj)` and Mach numbers
`Mj = |uj| / sqrt (γ * R * Tj)`, `M1 > 1` implies
`u1 > aStar`, `u2 < aStar` and `M2 < 1`.

The density ratio lies on the Hugoniot adiabat:
`ρ2 / ρ1 = ((γ + 1) * p2 + (γ - 1) * p1) / ((γ - 1) * p2 + (γ + 1) * p1)`
and `ρ2 / ρ1 = H (p2 / p1)`, where
`H(q) = (q + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * q + 1)`.
For compression `p2 > p1`, `1 < ρ2 / ρ1 < (γ + 1) / (γ - 1)`.
The strong-shock limit is the limit of this real function `H` as its pressure-ratio
argument tends to positive infinity, and equals `(γ + 1) / (γ - 1)`.
This upper limit equals `6` for `γ = 7 / 5` and `4` for `γ = 5 / 3`.

Sources: R. Courant and K. O. Friedrichs, *Supersonic Flow and Shock Waves*
(Interscience, 1948; Springer, 1976), Sections 63–67,
https://doi.org/10.1007/978-1-4684-9364-1;
L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987),
Sections 85 and 89, pp. 322–335; J. D. Anderson, *Modern Compressible Flow*,
3rd ed. (McGraw-Hill, 2003), Chapter 3. -/
public theorem_wanted prandtl_rankine_hugoniot_adiabat
    (γ R ρ1 u1 p1 T1 ρ2 u2 p2 T2 aStar : ℝ)
    (hγ : 1 < γ) (hR : 0 < R)
    (hρ1 : 0 < ρ1) (hp1 : 0 < p1) (hT1 : 0 < T1) (hu1 : 0 < u1)
    (hρ2 : 0 < ρ2) (hp2 : 0 < p2) (hT2 : 0 < T2) (hu2 : 0 < u2)
    (hjump : FluidDynamics.PerfectGasPorts.IsNormalShockJump
      γ R ρ1 u1 p1 T1 ρ2 u2 p2 T2)
    (hnt : ¬(ρ2 = ρ1 ∧ u2 = u1 ∧ p2 = p1 ∧ T2 = T1))
    (haStar : 0 < aStar)
    (hcritical1 : (γ + 1) / (2 * (γ - 1)) * aStar ^ 2 =
      γ / (γ - 1) * (p1 / ρ1) + u1 ^ 2 / 2)
    (hcritical2 : (γ + 1) / (2 * (γ - 1)) * aStar ^ 2 =
      γ / (γ - 1) * (p2 / ρ2) + u2 ^ 2 / 2) :
    let M1 := |u1| / Real.sqrt (γ * R * T1)
    let M2 := |u2| / Real.sqrt (γ * R * T2)
    let H : ℝ → ℝ := fun q =>
      (q + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * q + 1)
    (u1 ≠ u2 ∧ u1 * u2 = aStar ^ 2) ∧
    (1 < M1 → aStar < u1 ∧ u2 < aStar ∧ M2 < 1) ∧
    (ρ2 / ρ1 = ((γ + 1) * p2 + (γ - 1) * p1) /
      ((γ - 1) * p2 + (γ + 1) * p1) ∧ ρ2 / ρ1 = H (p2 / p1)) ∧
    (p1 < p2 → 1 < ρ2 / ρ1 ∧ ρ2 / ρ1 < (γ + 1) / (γ - 1)) ∧
    Tendsto H atTop (𝓝 ((γ + 1) / (γ - 1))) ∧
    (γ = 7 / 5 → (γ + 1) / (γ - 1) = 6) ∧
    (γ = 5 / 3 → (γ + 1) / (γ - 1) = 4)

end WantedExt.Physics
