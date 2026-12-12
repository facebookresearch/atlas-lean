/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Age at diagnosis and contact tracing on a random tree

This module states the age-profile and per-edge tracing formulas for the early phase of the
random-tree SIR model of Okolie, Müller and Kretzschmar. `IsStableAgeProfile` records the
separable age-profile equation and its renewal condition; `indexCaseAgeDensity` normalizes its
diagnosis intensity. `IsDownstreamState` records the susceptible and infected equations for one
downstream contact up to the focal case's diagnosis age. The wanted theorem derives the
Malthusian rate, normalized diagnosis-age density, basic reproduction number and per-contact
tracing formula from those equations.

Source: A. Okolie, J. Müller and M. Kretzschmar, "Parameter estimation for contact tracing in
graph-based models", *Journal of The Royal Society Interface* 20 (2023), 20230409,
https://doi.org/10.1098/rsif.2023.0409; arXiv:2307.08370v3, Sections 3--4,
https://doi.org/10.48550/arXiv.2307.08370.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RandomTreeContactTracingWanted

open MeasureTheory Set

/-- The age-dependent mean infection rate
`θ(a) = meanK * β * exp (-β * a)` of an infected individual with mean downstream degree
`meanK` and per-edge infection rate `β`.

Source: Okolie, Müller and Kretzschmar, arXiv:2307.08370v3, Section 3, immediately after
Equations (3)--(4). -/
noncomputable def infectivity (meanK β a : ℝ) : ℝ :=
  meanK * β * Real.exp (-β * a)

/-- A normalized stable infectious-age profile for a separable solution
`i(t, a) = I₀ * exp (lambda * t) * profile(a)` of the untraced age-structured model. The
profile starts at one, solves `profile' = -(lambda + α + sigma) * profile` on nonnegative ages,
and satisfies the renewal condition `1 = ∫₀∞ θ(a) * profile(a) da`.

Source: Okolie, Müller and Kretzschmar, arXiv:2307.08370v3, Section 3,
Equations (3)--(4) and the separable solution preceding Equation (5). -/
structure IsStableAgeProfile (meanK β α sigma lambda : ℝ) (profile : ℝ → ℝ) : Prop where
  /-- The stable age profile is normalized at infection age zero. -/
  initial : profile 0 = 1
  /-- The age profile solves the transport equation after separation of the time variable. -/
  dynamics : ∀ b ∈ Ici (0 : ℝ),
    HasDerivWithinAt profile (-(lambda + α + sigma) * profile b) (Ici 0) b
  /-- New infections satisfy the renewal condition. -/
  renewal : ∫ b in Ioi 0, infectivity meanK β b * profile b = 1

/-- The diagnosis-age density obtained by normalizing the constant diagnosis intensity
`sigma * profile(a)` over nonnegative infection ages:
`sigma * profile(a) / ∫₀∞ sigma * profile(b) db`.

Source: Okolie, Müller and Kretzschmar, arXiv:2307.08370v3, Section 3, Equation (5). -/
noncomputable def indexCaseAgeDensity (sigma : ℝ) (profile : ℝ → ℝ) (a : ℝ) : ℝ :=
  sigma * profile a / ∫ b in Ioi 0, sigma * profile b

/-- The untraced basic reproduction number
`R₀ = ∫₀∞ θ(a) * exp (-(α + sigma) * a) da`.

Source: Okolie, Müller and Kretzschmar, arXiv:2307.08370v3, Section 3, the display following
Equation (5). -/
noncomputable def basicReproductionNumber (meanK β α sigma : ℝ) : ℝ :=
  ∫ a in Ioi 0, infectivity meanK β a * Real.exp (-(α + sigma) * a)

/-- The susceptible and infected probabilities for one downstream contact while the focal case
has infection age in `[0, a]`. They start at `s₁(0) = 1`, `s₂(0) = 0` and solve
`s₁' = -β s₁`, `s₂' = β s₁ - (α + sigma) s₂` on that interval. The removed-state equation is
omitted because it does not enter the probability of tracing an infectious contact.

Source: Okolie, Müller and Kretzschmar, arXiv:2307.08370v3, Proposition 4.1 and its proof. -/
structure IsDownstreamState (β α sigma a : ℝ) (s₁ s₂ : ℝ → ℝ) : Prop where
  /-- The downstream contact is initially susceptible. -/
  susceptible_initial : s₁ 0 = 1
  /-- The downstream contact is initially uninfected. -/
  infected_initial : s₂ 0 = 0
  /-- Susceptibility is lost at infection rate `β`. -/
  susceptible_dynamics : ∀ u ∈ Icc (0 : ℝ) a,
    HasDerivWithinAt s₁ (-β * s₁ u) (Icc 0 a) u
  /-- Infection is gained from the susceptible state and lost by recovery or diagnosis. -/
  infected_dynamics : ∀ u ∈ Icc (0 : ℝ) a,
    HasDerivWithinAt s₂ (β * s₁ u - (α + sigma) * s₂ u) (Icc 0 a) u

/-- **Age at diagnosis and per-contact tracing probability on a random tree.**

Let `meanK > 1`, `β > 0`, `α ≥ 0`, `sigma > 0`, `p ∈ [0, 1]` and `a ≥ 0`. If `profile`
is a stable age profile with Malthusian rate `lambda`, then:

* `lambda = β * (meanK - 1) - α - sigma`;
* for every `b ≥ 0`, its normalized diagnosis-age density is
  `β * (meanK - 1) * exp (-(β * (meanK - 1)) * b)`;
* its untraced basic reproduction number is `meanK * β / (α + sigma + β)`.

If `s₁` and `s₂` solve the downstream-contact equations on `[0, a]`, then the probability
`p * s₂(a)` that the contact is traced while infected equals
`p * β / (α + sigma - β) * (exp (-βa) - exp (-(α + sigma)a))` when
`α + sigma ≠ β`, and equals its continuous limiting value `p * β * a * exp (-βa)` when
`α + sigma = β`. The bound on `p` records the source's probability domain; the algebraic
identity is linear in `p`, so the proof need not use that bound.

Source: Okolie, Müller and Kretzschmar, arXiv:2307.08370v3, Section 3, Equation (5), the
following display for `R₀`, and Proposition 4.1 with its proof. The equal-rate branch is the
continuous limiting case stated on the planned page. -/
theorem_wanted ageAtDiagnosis_and_perContactTracingProbability
    (meanK β α sigma p lambda a : ℝ) (profile s₁ s₂ : ℝ → ℝ)
    (hmeanK : 1 < meanK) (hβ : 0 < β) (hα : 0 ≤ α) (hsigma : 0 < sigma)
    (_hp : p ∈ Icc 0 1) (ha : 0 ≤ a)
    (hprofile : IsStableAgeProfile meanK β α sigma lambda profile)
    (hdownstream : IsDownstreamState β α sigma a s₁ s₂) :
    lambda = β * (meanK - 1) - α - sigma ∧
      (∀ b : ℝ, 0 ≤ b →
        indexCaseAgeDensity sigma profile b =
          β * (meanK - 1) * Real.exp (-(β * (meanK - 1)) * b)) ∧
      basicReproductionNumber meanK β α sigma = meanK * β / (α + sigma + β) ∧
      p * s₂ a =
        if α + sigma = β then p * β * a * Real.exp (-β * a)
        else p * (β / (α + sigma - β)) *
          (Real.exp (-β * a) - Real.exp (-(α + sigma) * a))

end WantedExt.Biology.Epidemiology.RandomTreeContactTracingWanted
