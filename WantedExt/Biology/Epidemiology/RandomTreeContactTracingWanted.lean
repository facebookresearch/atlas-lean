/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Age at diagnosis and contact tracing on a random tree -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RandomTreeContactTracingWanted

open MeasureTheory Set

/-- The age-dependent mean rate at which an infected individual produces downstream
infections on a random tree with mean downstream degree `meanK`. -/
noncomputable def infectivity (meanK β a : ℝ) : ℝ :=
  meanK * β * Real.exp (-β * a)

/-- The Euler--Lotka equation for the Malthusian rate of the untraced age-structured
infected population. -/
def SatisfiesEulerLotka (meanK β α sigma lambda : ℝ) : Prop :=
  ∫ a in Ioi 0, infectivity meanK β a * Real.exp (-(lambda + α + sigma) * a) = 1

/-- The age-at-diagnosis density obtained by normalizing the diagnosis intensity over the
stable infectious-age profile. -/
noncomputable def indexCaseAgeDensity (lambda α sigma a : ℝ) : ℝ :=
  sigma * Real.exp (-(lambda + α + sigma) * a) /
    ∫ b in Ioi 0, sigma * Real.exp (-(lambda + α + sigma) * b)

/-- The basic reproduction number before tracing: mean infectious output over one infectious
lifetime. -/
noncomputable def basicReproductionNumber (meanK β α sigma : ℝ) : ℝ :=
  ∫ a in Ioi 0, infectivity meanK β a * Real.exp (-(α + sigma) * a)

/-- The probability that a fixed downstream contact is infected and still infectious when the
focal case is diagnosed at age `a`, before multiplying by the edge-tracing probability. -/
noncomputable def infectedDownstreamProbability (β α sigma a : ℝ) : ℝ :=
  ∫ u in Icc 0 a,
    β * Real.exp (-β * u) * Real.exp (-(α + sigma) * (a - u))

/-- The probability that a fixed downstream contact is successfully traced while infectious
when the focal case is diagnosed at age `a`. -/
noncomputable def tracedDownstreamProbability (p β α sigma a : ℝ) : ℝ :=
  p * infectedDownstreamProbability β α sigma a

/-- **Age at diagnosis and per-contact tracing probability on a random tree.**

Consider the early phase of an SIR-type epidemic on a rooted random tree whose i.i.d.
downstream degree has mean `meanK > 1`. Infection along each downstream edge has rate `β`,
while an infected individual recovers unobserved at rate `α` or is diagnosed at rate `sigma`.
Ignoring the effect of tracing on the stable age structure, the Euler--Lotka equation gives the
Malthusian rate `lambda = β (meanK - 1) - α - sigma`. Conditional on the exponentially growing
major-outbreak phase, the normalized age-at-diagnosis density is exponential with rate
`β (meanK - 1)`, and the basic reproduction number is
`meanK * β / (α + sigma + β)`.

If the focal individual is diagnosed at age `a`, a fixed downstream contact was infected at
some `u ∈ [0, a]` with density `β exp (-βu)` and remains infectious to age `a` with probability
`exp (-(α + sigma)(a-u))`. Independent edge tracing with probability `p` therefore gives the
stated closed form. The second branch is the continuous limiting case
`α + sigma = β`.

Source: A. Okolie, J. Müller and M. Kretzschmar, "Parameter estimation for contact tracing in
graph-based models", *Journal of The Royal Society Interface* 20 (2023), 20230409, Sections 2--3,
Equation (5), and Proposition 4.1, https://doi.org/10.1098/rsif.2023.0409. -/
theorem_wanted ageAtDiagnosis_and_perContactTracingProbability
    (meanK β α sigma p lambda a : ℝ) (hmeanK : 1 < meanK) (hβ : 0 < β)
    (hα : 0 ≤ α) (hsigma : 0 < sigma) (hp : p ∈ Icc 0 1) (hlambda : 0 < lambda)
    (ha : 0 ≤ a) (hEulerLotka : SatisfiesEulerLotka meanK β α sigma lambda) :
    lambda = β * (meanK - 1) - α - sigma ∧
      (∀ b : ℝ, 0 ≤ b →
        indexCaseAgeDensity lambda α sigma b =
          β * (meanK - 1) * Real.exp (-(β * (meanK - 1)) * b)) ∧
      basicReproductionNumber meanK β α sigma = meanK * β / (α + sigma + β) ∧
      tracedDownstreamProbability p β α sigma a =
        if α + sigma = β then p * β * a * Real.exp (-β * a)
        else p * (β / (α + sigma - β)) *
          (Real.exp (-β * a) - Real.exp (-(α + sigma) * a))

end WantedExt.Biology.Epidemiology.RandomTreeContactTracingWanted
