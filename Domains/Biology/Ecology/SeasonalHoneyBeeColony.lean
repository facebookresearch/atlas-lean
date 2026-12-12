/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Seasonal honey bee colony model

The rescaled honey bee and mite equations, Models (3) and (4), of J. Chen, J. O. Rodriguez
Rincon, G. DeGrandi-Hoffman, J. Fewell, J. Harrison and Y. Kang, *Impacts of seasonality and
parasitism on honey bee population dynamics*, J. Math. Biol. 87 (2023), article 19,
doi:10.1007/s00285-023-01952-2 (authors' copy arXiv:2306.13300: the rescaling on p. 5 and
Models (3)–(4) on p. 6).

The source models a colony of `H` adult bees and `M` mites (Model (2), p. 5), with egg-laying
rate `r(t)` (bees per day), mite parasitism rate `a` (per day), attachment constants `b` (bees)
and `c`, conversion rate `σ`, half-saturation constant `K` (`√K` in bees) and death rates `d_h`
and `d_m` (per day), in the units of its parameter table (p. 5). It rescales `u = (c/b) H`,
`v = (c/(bσ)) M`, `K̂ = K c²/b²`, `ω = aσ/c`, `r̄(t) = r(t) c/b`, `d̄_h = d_h` and `d̄_m = d_m`
(p. 5). The variables here are the rescaled adult bee population `u` and mite population `v`;
the rates `r̄`, `ω`, `d̄_h` and `d̄_m` are per day, and time, season length and peak phase are
measured in days.

The equations are nonautonomous. A solution is read only at times at or after the initial time
`0`, and its derivative at `0` is a right derivative.

## Main definitions

* `Parameters`: the parameters of the bee-only equation.
* `beeRHS`: the right-hand side of the bee-only equation, Model (4).
* `coupledRHS`: the right-hand side of the bee and mite equations, Model (3).
* `IsBeeSolution`, `IsCoupledSolution`: nonnegative solutions on `[0, ∞)`.
* `IsStableAtInitialPhase`: Lyapunov stability among solutions that start at time `0`.
-/

@[expose] public section

namespace Domains.Biology.Ecology.SeasonalHoneyBeeColony

noncomputable section

/-- **Parameters of the seasonal honey bee equation.** The rescaled mean egg-laying rate `r₀`
(per day), adult bee mortality `d̄_h` (per day), rescaled half-saturation constant `K̂`,
seasonal intensity `ε` (dimensionless), season length `γ` (days) and cosine phase shift `ψ`
(days) of Model (4) of Chen et al., J. Math. Biol. 87 (2023), article 19
(arXiv:2306.13300, p. 6). The structure imposes no sign conditions; statements about the model
state the ones they need. -/
structure Parameters where
  /-- The rescaled mean egg-laying rate `r₀`, per day. -/
  meanRate : ℝ
  /-- The adult bee mortality `d̄_h`, per day. -/
  mortality : ℝ
  /-- The rescaled half-saturation constant `K̂ = K c²/b²` of brood survival. -/
  halfSaturation : ℝ
  /-- The seasonal intensity `ε`, dimensionless. -/
  intensity : ℝ
  /-- The season length `γ`, in days. -/
  seasonLength : ℝ
  /-- The time shift `ψ` in the seasonal cosine, in days. -/
  peakPhase : ℝ

/-- **Brood recruitment.** For the rescaled half-saturation constant `K̂` and adult population
`u`, the recruitment factor `f(u) = u² / (K̂ + u²)` of Models (3)–(4) of Chen et al., J. Math.
Biol. 87 (2023), article 19 (arXiv:2306.13300, p. 6). Lean's convention `x / 0 = 0` gives
`f(u) = 0` where `K̂ + u² = 0`. -/
def recruitment (K u : ℝ) : ℝ := u ^ 2 / (K + u ^ 2)

/-- **Brood recruitment derivative formula.** The expression `2 K̂ u / (K̂ + u²)²` is the
derivative of `recruitment K̂` at `u` when `K̂ > 0`. Theorems 3 and 6 of Chen et al., J. Math.
Biol. 87 (2023), article 19 (arXiv:2306.13300, pp. 9 and 13), use this derivative. -/
def recruitmentSlope (K u : ℝ) : ℝ := 2 * K * u / (K + u ^ 2) ^ 2

/-- **Seasonal egg-laying rate.** The rescaled rate `r̄(t) = r₀ (1 + ε cos(2π (t - ψ) / γ))`, per
day, at time `t` in days, of Chen et al., J. Math. Biol. 87 (2023), article 19 (arXiv:2306.13300,
Eq. (1), p. 4, rescaled on p. 5). Lean's convention `x / 0 = 0` gives `r̄(t) = r₀ (1 + ε)` when
`γ = 0`. -/
def layingRate (p : Parameters) (t : ℝ) : ℝ :=
  p.meanRate * (1 + p.intensity * Real.cos (2 * Real.pi * (t - p.peakPhase) / p.seasonLength))

/-- **Bee-only equation.** The right-hand side `r̄(t) f(u) - d̄_h u` of the rescaled bee-only
Model (4) of Chen et al., J. Math. Biol. 87 (2023), article 19 (arXiv:2306.13300, p. 6), at time
`t` and adult population `u`, with `f` the brood recruitment factor. -/
def beeRHS (p : Parameters) (t u : ℝ) : ℝ :=
  layingRate p t * recruitment p.halfSaturation u - p.mortality * u

/-- **Mite gain.** The per-mite parasitism term `g(u) = ω u / (1 + u)` of Model (3) of Chen et al.,
J. Math. Biol. 87 (2023), article 19 (arXiv:2306.13300, p. 6), for the rescaled parasitism rate
`ω` (per day) and adult population `u`. -/
def miteGain (ω u : ℝ) : ℝ := ω * u / (1 + u)

/-- **Bee and mite equations.** The right-hand side of the rescaled Model (3) of Chen et al.,
J. Math. Biol. 87 (2023), article 19 (arXiv:2306.13300, p. 6), at time `t` and state
`z = (u, v)` of adult bees `u` and mites `v`: `u' = r̄(t) f(u) - d̄_h u - g(u) v` and
`v' = (g(u) - d̄_m) v`, with `g` the mite gain for the rate `ω` and mite mortality `d̄_m`
(per day). -/
def coupledRHS (p : Parameters) (ω dm t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (beeRHS p t z.1 - miteGain ω z.1 * z.2, (miteGain ω z.1 - dm) * z.2)

/-- **Critical egg-laying rate.** The rate `R = 2 d̄_h √K̂`, per day, with which Proposition 1 and
Theorem 2 of Chen et al., J. Math. Biol. 87 (2023), article 19 (arXiv:2306.13300, pp. 6 and 8),
compare the egg-laying rates. -/
def criticalRate (p : Parameters) : ℝ := 2 * p.mortality * Real.sqrt p.halfSaturation

/-- **Lower root.** For a rate `r`, the number `u₋(r) = (r - √(r² - 4 d̄_h² K̂)) / (2 d̄_h)`,
displayed as the equilibrium `u₁*` for `r = r₀` before Proposition 1 of Chen et al., J. Math.
Biol. 87 (2023), article 19 (arXiv:2306.13300, p. 6). For `r² < 4 d̄_h² K̂`, `Real.sqrt` returns
`0` on the negative discriminant. -/
def lowerRoot (p : Parameters) (r : ℝ) : ℝ :=
  (r - Real.sqrt (r ^ 2 - 4 * p.mortality ^ 2 * p.halfSaturation)) / (2 * p.mortality)

/-- **Upper root.** For a rate `r`, the number `u₊(r) = (r + √(r² - 4 d̄_h² K̂)) / (2 d̄_h)`,
displayed as the equilibrium `u₂*` for `r = r₀` before Proposition 1 of Chen et al., J. Math.
Biol. 87 (2023), article 19 (arXiv:2306.13300, p. 6). For `r² < 4 d̄_h² K̂`, `Real.sqrt` returns
`0` on the negative discriminant. -/
def upperRoot (p : Parameters) (r : ℝ) : ℝ :=
  (r + Real.sqrt (r ^ 2 - 4 * p.mortality ^ 2 * p.halfSaturation)) / (2 * p.mortality)

/-- **Nominal peak egg-laying rate.** The expression `r_M = r₀ (1 + ε)`, per day, from Theorem 2
of Chen et al., J. Math. Biol. 87 (2023), article 19 (arXiv:2306.13300, p. 8). Under the seasonal
assumptions `r₀ > 0`, `0 < ε < 1`, and `γ > 0`, this is the maximum of `layingRate`. -/
def peakRate (p : Parameters) : ℝ := p.meanRate * (1 + p.intensity)

/-- **Nominal trough egg-laying rate.** The expression `r_m = r₀ (1 - ε)`, per day, from Theorem 2
of Chen et al., J. Math. Biol. 87 (2023), article 19 (arXiv:2306.13300, p. 8). Under the seasonal
assumptions `r₀ > 0`, `0 < ε < 1`, and `γ > 0`, this is the minimum of `layingRate`. -/
def troughRate (p : Parameters) : ℝ := p.meanRate * (1 - p.intensity)

/-- **Solutions of the bee-only equation.** A function `u` of time in days is a solution of the
bee-only equation, Model (4) of Chen et al., J. Math. Biol. 87 (2023), article 19
(arXiv:2306.13300, p. 6), when for every `t ≥ 0` the population `u t` is nonnegative and `u` has
derivative `beeRHS p t (u t)` at `t` within `[0, ∞)`, a right derivative at `t = 0`. Values at
negative times are not read. -/
def IsBeeSolution (p : Parameters) (u : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, 0 ≤ u t ∧ HasDerivWithinAt u (beeRHS p t (u t)) (Set.Ici 0) t

/-- **Solutions of the bee and mite equations.** A function `z` of time in days with values
`(u, v)` is a solution of Model (3) of Chen et al., J. Math. Biol. 87 (2023), article 19
(arXiv:2306.13300, p. 6), for the mite parameters `ω` and `d̄_m`, when for every `t ≥ 0` both
populations are nonnegative and `z` has derivative `coupledRHS p ω dm t (z t)` at `t` within
`[0, ∞)`, a right derivative at `t = 0`. Values at negative times are not read. -/
def IsCoupledSolution (p : Parameters) (ω dm : ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ≥ 0, 0 ≤ z t ∧ HasDerivWithinAt z (coupledRHS p ω dm t (z t)) (Set.Ici 0) t

/-- **Stability at the initial phase.** A reference trajectory in a metric space is Lyapunov
stable among the trajectories that satisfy `IsSolution` when for every `ε > 0` there is `δ > 0`
such that every such trajectory starting within `δ` of the reference at time `0` stays within
`ε` of it at every time `t ≥ 0`. Nearby admissible solutions start at the same phase of the
forcing, at time zero; stability up to time shifts is not asked for. This notion is used here for
the periodic solutions of Theorems 3 and 6 of Chen et al., J. Math. Biol. 87 (2023), article 19
(arXiv:2306.13300, pp. 9 and 13). -/
def IsStableAtInitialPhase {X : Type*} [MetricSpace X] (IsSolution : (ℝ → X) → Prop)
    (reference : ℝ → X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ trajectory : ℝ → X,
    IsSolution trajectory → dist (trajectory 0) (reference 0) < δ →
      ∀ t ≥ 0, dist (trajectory t) (reference t) < ε

end

end Domains.Biology.Ecology.SeasonalHoneyBeeColony
