/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tumour burden under exponentially decaying radiation kill

A tumour of size `x(t) > 0` grows exponentially at net rate `p₁ > 0` and is
killed by a permanently implanted radioactive source whose dose rate decays
exponentially with decay constant `lam > 0`, with kill coefficient `s₁ ≥ 0`
and no immune response. For iodine-125 (half-life `59.4` days),
`lam = ln 2 / 59.4` per day; the implanted seeds are sealed and do not leave
the tumour, so the dose rate follows the isotope decay law. The tumour obeys
`dx/dt = (p₁ - s₁ e^{-lam t}) x` with `x(0) = x₀ > 0` for `t ≥ 0`, whose
unique solution on `[0, ∞)` is
`x(t) = x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))`. Hence `log x` is convex on
`[0, ∞)` (strictly when `s₁ > 0`); the tumour never shrinks if `s₁ ≤ p₁` and
otherwise falls then rises about `t* = log(s₁/p₁)/lam` with no interior local
maximum; the total log-kill `∫₀^∞ s₁ e^{-lam t} = s₁/lam` is finite with
`x(t) e^{-p₁ t} → x₀ e^{-s₁/lam}`; and with `p₁ > 0` the tumour eventually
regrows without another mechanism of control.

Source: Y. Yamamoto et al., "Tumour and immune cell dynamics explain the PSA
bounce after prostate cancer brachytherapy", British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Materials and methods, "Mathematical
modelling", Equation (1a).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.LocalExtr
public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix

@[expose] public section

namespace WantedExt.Biology.TumourBurdenRadiationWanted

open MeasureTheory Filter Topology Set

/-- Net per-capita growth rate `p₁ - s₁ e^{-lam t}` at time `t`: exponential
growth at `p₁` minus radiation kill with exponentially decaying dose rate. -/
noncomputable def rate (p1 s1 lam : ℝ) (t : ℝ) : ℝ :=
  p1 - s1 * Real.exp (-lam * t)

/-- Log-burden `p₁ t - s₁/lam (1 - e^{-lam t})`, with `s₁/0 = 0`: the exponent of the
explicit burden. -/
noncomputable def logBurden (p1 s1 lam : ℝ) (t : ℝ) : ℝ :=
  p1 * t - s1 / lam * (1 - Real.exp (-lam * t))

/-- Explicit tumour burden `x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))`, that is,
`x₀ exp(logBurden)`. For `p₁ > 0`, `lam > 0`, `s₁ ≥ 0` and `x₀ > 0`,
`tumour_burden_exponential_kill` states (not proved here) that it is the unique solution of
the radiation-kill equation on `[0, ∞)` with `x(0) = x₀`. -/
noncomputable def burden (p1 s1 lam x0 : ℝ) (t : ℝ) : ℝ :=
  x0 * Real.exp (logBurden p1 s1 lam t)

/-- Nadir time `log(s₁/p₁)/lam`, with `x/0 = 0` and `log` extended by `log 0 = 0` and
`log x = log |x|`. For `p₁ > 0`, `lam > 0` and `p₁ < s₁`, `tumour_burden_exponential_kill`
states (not proved here) that the tumour attains its minimum there. -/
noncomputable def tStar (p1 s1 lam : ℝ) : ℝ :=
  Real.log (s1 / p1) / lam

/-- **Tumour burden under exponentially decaying radiation kill.** Let `p₁ > 0`,
`lam > 0`, `s₁ ≥ 0` and `x₀ > 0`, and let `x` satisfy `x(0) = x₀` and
`dx/dt = (p₁ - s₁ e^{-lam t}) x` on `[0, ∞)`. Then `x` equals the explicit
burden `x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))` on `[0, ∞)`; `log x` is convex
on `[0, ∞)`, strictly when `s₁ > 0`, with second derivative
`s₁ lam e^{-lam t} ≥ 0`; `x` is monotone on `[0, ∞)` if `s₁ ≤ p₁`, and if
`p₁ < s₁` it strictly falls on `[0, t*]`, strictly rises on `[t*, ∞)` and
attains `x₀ exp(p₁ t* - (s₁ - p₁)/lam)` at `t* = log(s₁/p₁)/lam`; `x` has no
interior local maximum; the total log-kill is finite with
`∫₀^∞ s₁ e^{-lam t} = s₁/lam`; `x(t) e^{-p₁ t} → x₀ e^{-s₁/lam}`; and `x → ∞`.

For iodine-125 the decay constant is `lam = ln 2 / 59.4` per day; the theorem
is stated for general `lam > 0`. Uniqueness on `[0, ∞)` is the instance of
global existence and uniqueness for homogeneous linear ODEs
(`ODE.existsUnique_hasDerivAt_eq_continuousLinearMap`) for this rate.

Source: Y. Yamamoto et al., British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Equation (1a). -/
public theorem_wanted tumour_burden_exponential_kill
    (p1 s1 lam x0 : ℝ) (hp1 : 0 < p1) (hlam : 0 < lam) (hs1 : 0 ≤ s1)
    (hx0 : 0 < x0) (x : ℝ → ℝ) (hx0_eq : x 0 = x0)
    (hODE : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (rate p1 s1 lam t * x t) (Ici 0) t) :
    (burden p1 s1 lam x0 0 = x0 ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (burden p1 s1 lam x0)
        (rate p1 s1 lam t * burden p1 s1 lam x0 t) (Ici 0) t) ∧
    (∀ t ∈ Ici (0 : ℝ), x t = burden p1 s1 lam x0 t) ∧
    (∀ t ∈ Ici (0 : ℝ), 0 < x t) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => Real.log (x u))
      (rate p1 s1 lam t) (Ici 0) t) ∧
    (∀ t : ℝ, HasDerivAt (rate p1 s1 lam)
      (s1 * lam * Real.exp (-lam * t)) t) ∧
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t => Real.log (x t)) ∧
    (0 < s1 → StrictConvexOn ℝ (Ici (0 : ℝ)) (fun t => Real.log (x t))) ∧
    (s1 ≤ p1 → MonotoneOn x (Ici (0 : ℝ))) ∧
    (p1 < s1 →
      0 < tStar p1 s1 lam ∧
      StrictAntiOn x (Icc 0 (tStar p1 s1 lam)) ∧
      StrictMonoOn x (Ici (tStar p1 s1 lam)) ∧
      x (tStar p1 s1 lam) =
        x0 * Real.exp (p1 * tStar p1 s1 lam - (s1 - p1) / lam)) ∧
    (∀ t : ℝ, 0 < t → ¬ IsLocalMax x t) ∧
    IntegrableOn (fun t => s1 * Real.exp (-lam * t)) (Ioi (0 : ℝ)) ∧
    ((∫ t in Ioi (0 : ℝ), s1 * Real.exp (-lam * t)) = s1 / lam) ∧
    Tendsto (fun t => x t * Real.exp (-p1 * t)) atTop
      (𝓝 (x0 * Real.exp (-s1 / lam))) ∧
    Tendsto x atTop atTop

end WantedExt.Biology.TumourBurdenRadiationWanted
