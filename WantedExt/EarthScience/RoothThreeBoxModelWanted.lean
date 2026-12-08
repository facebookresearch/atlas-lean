/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.Overturning
public import WantedExt.EarthScience.StommelReducedDynamicsWanted

@[expose] public section

namespace EarthScience

/-- **Rooth three-box salinity equations in both overturning regimes.**
Rooth's three-box interhemispheric thermohaline model, with southern polar box 1,
equatorial box 2, and northern polar box 3. All parameters are real; the volumes, reference
salinity, equation-of-state coefficients, and hydraulic constant are positive. Polar temperatures
are fixed. The freshwater fluxes are unrestricted, and the signed equatorial freshwater flux
balances the two polar fluxes: `F2 = -(F1 + F3)`.

At the specified time `t`, assume the density-driven transport law and the fixed-volume
upwind salinity budgets. Positive transport denotes northern sinking, with surface flow
`1 → 2 → 3` and deep return `3 → 1`; negative transport denotes southern sinking, with
surface flow `3 → 2 → 1` and deep return `1 → 3`. The conditional donor salinities yield
the displayed Rooth equations in both regimes, including zero in the nonnegative branch.
The transport splits into thermal and haline contributions, and the volume-weighted total
salt has derivative zero at `t`. Conservation is stated pointwise. The two-box conventions
are those of
`stommel_exchange_sign` and `overturning_total_salt_deriv`; the reduced two-box dynamics are
recorded separately in `stommel_nondimensional_reduced_dynamics`.

Sources: C. Rooth, *Hydrology and ocean circulation*, Progress in Oceanography 11(2) (1982),
131–149, §3, https://doi.org/10.1016/0079-6611%2882%2990006-4;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §21.3,
https://doi.org/10.1017/9781107588417. -/
theorem_wanted rooth_three_box_salinity_equations
    (V1 V2 V3 T1 T3 S0 alpha beta k F1 F2 F3 q t : ℝ) (S1 S2 S3 : ℝ → ℝ)
    (hV1 : 0 < V1) (hV2 : 0 < V2) (hV3 : 0 < V3)
    (hS0 : 0 < S0) (halpha : 0 < alpha) (hbeta : 0 < beta) (hk : 0 < k)
    (hF2 : F2 = -(F1 + F3))
    (hq : q = k * (alpha * (T1 - T3) + beta * (S3 t - S1 t)))
    (h1 : HasDerivAt S1
      ((|q| * ((if 0 ≤ q then S3 t else S2 t) - S1 t) - S0 * F1) / V1) t)
    (h2 : HasDerivAt S2
      ((|q| * ((if 0 ≤ q then S1 t else S3 t) - S2 t) - S0 * F2) / V2) t)
    (h3 : HasDerivAt S3
      ((|q| * ((if 0 ≤ q then S2 t else S1 t) - S3 t) - S0 * F3) / V3) t) :
    let qT := k * alpha * (T1 - T3)
    q = qT + k * beta * (S3 t - S1 t) ∧
    (0 ≤ q →
      HasDerivAt S1 ((q * (S3 t - S1 t) - S0 * F1) / V1) t ∧
      HasDerivAt S2 ((q * (S1 t - S2 t) + S0 * (F1 + F3)) / V2) t ∧
      HasDerivAt S3 ((q * (S2 t - S3 t) - S0 * F3) / V3) t) ∧
    (q < 0 →
      |q| = -q ∧
      HasDerivAt S1 ((|q| * (S2 t - S1 t) - S0 * F1) / V1) t ∧
      HasDerivAt S2 ((|q| * (S3 t - S2 t) + S0 * (F1 + F3)) / V2) t ∧
      HasDerivAt S3 ((|q| * (S1 t - S3 t) - S0 * F3) / V3) t) ∧
    HasDerivAt (fun s => V1 * S1 s + V2 * S2 s + V3 * S3 s) 0 t

end EarthScience
