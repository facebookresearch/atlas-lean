/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Bahcall–Wolf stellar cusp around a massive black hole -/

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- Mass density of an isotropic population of stars of mass `m` with distribution function
`f(ℰ) = K ℰ^p` of the binding energy `ℰ = GM•/r - v²/2 > 0` in the Kepler potential of a point
mass `M•`: `ρ(r) = 4πm ∫₀^{√(2GM•/r)} K (GM•/r - v²/2)^p v² dv`. -/
noncomputable def galKeplerDensity (G Mbh m K p r : ℝ) : ℝ :=
  4 * Real.pi * m * ∫ v in (0 : ℝ)..Real.sqrt (2 * G * Mbh / r),
    K * (G * Mbh / r - v ^ 2 / 2) ^ p * v ^ 2

/-- Kepler density of states `g(ℰ) = 16π² ∫₀^{GM•/ℰ} r² √(2(GM•/r - ℰ)) dr` (phase-space volume
per unit binding energy), so that the number of stars per unit energy is `N(ℰ) = g(ℰ) f(ℰ)`. -/
noncomputable def galKeplerDOS (G Mbh E : ℝ) : ℝ :=
  16 * Real.pi ^ 2 * ∫ r in (0 : ℝ)..G * Mbh / E, r ^ 2 * Real.sqrt (2 * (G * Mbh / r - E))

end

/-- **Bahcall–Wolf cusp: power-law structure.** In the Kepler potential of a point mass `M•`:
1. for `f = K ℰ^p` with `p > -1`, the density is `ρ(r) = C r^{-(3/2 + p)}` for a constant
   `C > 0`, and the density of states is `g(ℰ) = √2 π³ (GM•)³ ℰ^{-5/2}`, so
   `N(ℰ) = g(ℰ) f(ℰ) ∝ ℰ^{p - 5/2}`;
2. for the Bahcall–Wolf exponent `p = 1/4` the cusp is `ρ ∝ r^{-7/4}` and `N(ℰ) ∝ ℰ^{-9/4}`.

The Fokker–Planck statements of the page (vanishing particle flux and constant nonzero energy
flux of `f ∝ ℰ^{1/4}`, and convergence of the time-dependent problem) are not stated here.

Sources: J. N. Bahcall and R. A. Wolf, "Star distribution around a massive black hole in a
globular cluster", Astrophys. J. 209 (1976), 214–232, <https://doi.org/10.1086/154711>;
J. Binney and S. Tremaine, *Galactic Dynamics*, 2nd ed. (Princeton University Press, 2008),
Sections 7.4–7.5. -/
public theorem_wanted bahcall_wolf_cusp (G Mbh m K : ℝ) (hG : 0 < G) (hM : 0 < Mbh)
    (hm : 0 < m) (hK : 0 < K) :
    (∀ p : ℝ, -1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ r : ℝ, 0 < r → galKeplerDensity G Mbh m K p r = C * r ^ (-(3 / 2 + p))) ∧
    (∀ E : ℝ, 0 < E →
      galKeplerDOS G Mbh E = Real.sqrt 2 * Real.pi ^ 3 * (G * Mbh) ^ 3 * E ^ (-(5 / 2 : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      galKeplerDensity G Mbh m K (1 / 4) r = C * r ^ (-(7 / 4 : ℝ))) ∧
    ∀ E : ℝ, 0 < E → galKeplerDOS G Mbh E * (K * E ^ (1 / 4 : ℝ)) =
      Real.sqrt 2 * Real.pi ^ 3 * (G * Mbh) ^ 3 * K * E ^ (-(9 / 4 : ℝ))

end WantedExt.Physics.GalacticDynamics
