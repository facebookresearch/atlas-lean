/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Branching-process quantities of an SI epidemic on a monogamous partnership network

Lashari and Trapman approximate the early phase of an SI epidemic on a dynamic partnership
network with `n` binding sites per individual by branching processes. Individuals enter at rate
`μ N` and leave at rate `μ`; free binding sites pair at rate `ρ / (n N)` per pair; partnerships
separate at rate `σ`; infection passes at rate `β` within each infected–susceptible partnership;
and entrants arrive with a `Bin(n, p_in)` number of partners, where `p_in = 1 - F` and `F` is the
free-site fraction that makes the number of partners stationary.

This file defines the closed-form quantities of that paper as functions of real parameters,
without any claim about them:

* `freeSiteFractionRoot ρ σ`: the free-site fraction `F = (-σ + √(σ² + 4ρσ)) / (2ρ)`
  (`ρ F² = σ (1 - F)`), and `freeSiteFractionDrift ρ σ μ pIn F`: the right-hand side of the
  differential equation for the empirical free-site fraction.
* `naiveR0 n β σ μ F` and `naiveMinorOutbreakProb R₀ σ μ`: the formulas that the source gives for
  the offspring mean `R₀` of the naive branching process and its extinction probability `q_φ` for
  `n = 1`, expressed through `R₀`. The naive process itself is not defined.
* `offspringProbZero`, `offspringProbTwo`, `offspringProbOne` and `offspringLaw`: the law of the
  number `Y ∈ {0, 1, 2}` of new free binding sites that one free binding site of an infected
  individual produces (`n = 1`), as a measure on `ℕ` that can serve as the offspring law of
  `MathlibExt.Probability.GaltonWatson`.
* `offspringMeanFormula β σ μ F`: the closed form `R̂₀` of the offspring mean `E Y`.
* `minorOutbreakProb β σ μ F` and `minorOutbreakProbOfR0 R₀ σ μ`: the two closed forms of the
  probability `q̂_φ` of a minor outbreak.

All divisions are Lean divisions (`x / 0 = 0`); the statements that use these functions carry the
positivity hypotheses under which the formulas are meaningful.

## References

* A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic partnership
  network*, Journal of Mathematical Biology 76(1) (2018) 265–294,
  <https://doi.org/10.1007/s00285-017-1147-0>: Lemma 1, Eqs. (1)–(5) and (7)–(9), and Section 3.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Domains.Biology.Epidemiology.BindingSiteBranchingProcess

/-- **Free-site fraction of the entrant-partnered network (formula).** For a pairing rate `ρ` and
a separation rate `σ`, `freeSiteFractionRoot ρ σ = (-σ + √(σ² + 4ρσ)) / (2ρ)`, the value that the
source gives for the free-site fraction `F`, to which it chooses the probability `p_in = 1 - F`
that an entrant has a partner. With `ρ = 0` the Lean value is `0` (`x / 0 = 0`), and `√` of a
negative number is `0`. That it solves `ρ F² = σ (1 - F)` is a wanted statement.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eqs. (1) and (2). -/
noncomputable def freeSiteFractionRoot (ρ σ : ℝ) : ℝ :=
  (-σ + √(σ ^ 2 + 4 * ρ * σ)) / (2 * ρ)

/-- **Drift of the empirical free-site fraction.** For a pairing rate `ρ`, a separation rate `σ`,
a death rate `μ`, the entrants' occupied-site probability `pIn` and a free-site fraction `F`,
`freeSiteFractionDrift ρ σ μ pIn F = -ρ F² + σ (1 - F) - 2 μ (pIn - (1 - F))`, the right-hand side
of the differential equation `dF/dt = …` that the fraction of free binding sites follows as the
population size tends to infinity.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Lemma 1, Eq. (3). -/
def freeSiteFractionDrift (ρ σ μ pIn F : ℝ) : ℝ :=
  -ρ * F ^ 2 + σ * (1 - F) - 2 * μ * (pIn - (1 - F))

/-- **Offspring mean of the naive branching process (formula).** For `n` binding sites per
individual, transmission rate `β`, separation rate `σ`, death rate `μ` and free-site fraction `F`,
`naiveR0 n β σ μ F = β (1 - F) ((σ + μ)² + (n - 1) (σ + 2μ) (σ + μ + μ F)) /
(μ (σ + μ + μ F) (β + σ + 2μ))`. This is only the closed form that the source gives for the
offspring mean `R₀` of the branching process that treats the infected binding sites of an
individual as independent offspring; that process is not defined here.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eq. (4). -/
noncomputable def naiveR0 (n : ℕ) (β σ μ F : ℝ) : ℝ :=
  β * (1 - F) * ((σ + μ) ^ 2 + ((n : ℝ) - 1) * (σ + 2 * μ) * (σ + μ + μ * F)) /
    (μ * (σ + μ + μ * F) * (β + σ + 2 * μ))

/-- **Extinction probability of the naive branching process (formula).** For a real `R₀`, a
separation rate `σ` and a death rate `μ`,
`naiveMinorOutbreakProb R₀ σ μ = 1 / R₀ - μ (R₀ - 1) / ((σ + μ) R₀)`. This is only the closed form
that the source gives for the extinction probability `q_φ` of the naive branching process when
`n = 1`, the ancestor has no partner and `R₀` is its offspring mean (`naiveR0 1 β σ μ F`); that
process is not defined here.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eq. (5). -/
noncomputable def naiveMinorOutbreakProb (R₀ σ μ : ℝ) : ℝ :=
  1 / R₀ - μ * (R₀ - 1) / ((σ + μ) * R₀)

/-- **Probability that a free binding site produces no new free binding site.**
`P(Y = 0) = μ (σ + μ + (β + μ) F) / ((σ (1 - F) + μ) (β + σ + 2μ))`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eq. (7). -/
noncomputable def offspringProbZero (β σ μ F : ℝ) : ℝ :=
  μ * (σ + μ + (β + μ) * F) / ((σ * (1 - F) + μ) * (β + σ + 2 * μ))

/-- **Probability that a free binding site produces two new free binding sites.**
`P(Y = 2) = σ β (σ + μ) (1 - F) / ((σ (1 - F) + μ) (σ + 2μ) (β + σ + 2μ))`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eq. (7). -/
noncomputable def offspringProbTwo (β σ μ F : ℝ) : ℝ :=
  σ * β * (σ + μ) * (1 - F) / ((σ * (1 - F) + μ) * (σ + 2 * μ) * (β + σ + 2 * μ))

/-- **Probability that a free binding site produces one new free binding site.**
`P(Y = 1) = 1 - P(Y = 0) - P(Y = 2)`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eq. (7) (the middle probability, as the
complement of the other two). -/
noncomputable def offspringProbOne (β σ μ F : ℝ) : ℝ :=
  1 - offspringProbZero β σ μ F - offspringProbTwo β σ μ F

/-- **Offspring law of the free-binding-site branching process.** The measure on `ℕ` with mass
`P(Y = 0)` (`offspringProbZero`) at `0`, `P(Y = 1)` (`offspringProbOne`) at `1` and `P(Y = 2)`
(`offspringProbTwo`) at `2`, each taken as `0` when negative. It is a probability measure when
the three values are nonnegative (they sum to `1` by definition of `P(Y = 1)`); it can serve as
the offspring law of `MathlibExt.Probability.GaltonWatson`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eq. (7). -/
noncomputable def offspringLaw (β σ μ F : ℝ) : Measure ℕ :=
  ENNReal.ofReal (offspringProbZero β σ μ F) • Measure.dirac 0 +
    ENNReal.ofReal (offspringProbOne β σ μ F) • Measure.dirac 1 +
    ENNReal.ofReal (offspringProbTwo β σ μ F) • Measure.dirac 2

/-- **Closed form of the offspring mean `R̂₀`.**
`R̂₀ = (σ + μ)² (σ + 2μ + 2β) (1 - F) / ((σ (1 - F) + μ) (σ + 2μ) (β + σ + 2μ))`, the closed form
that the source gives for `E Y`, which it calls the threshold parameter of the free-binding-site
branching process.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eq. (8). -/
noncomputable def offspringMeanFormula (β σ μ F : ℝ) : ℝ :=
  (σ + μ) ^ 2 * (σ + 2 * μ + 2 * β) * (1 - F) /
    ((σ * (1 - F) + μ) * (σ + 2 * μ) * (β + σ + 2 * μ))

/-- **Closed form of the minor-outbreak probability `q̂_φ`.**
`q̂_φ = min 1 (μ (σ + 2μ) (σ + μ + (β + μ) F) / (σ β (σ + μ) (1 - F)))`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2 (the minimal root of the
fixed-point equation of Eq. (7)'s generating function, before Eq. (9)). -/
noncomputable def minorOutbreakProb (β σ μ F : ℝ) : ℝ :=
  min 1 (μ * (σ + 2 * μ) * (σ + μ + (β + μ) * F) / (σ * β * (σ + μ) * (1 - F)))

/-- **Minor-outbreak probability in terms of `R₀`.**
`q̂_φ = min 1 (1 / R₀ - μ (R₀ - 1) / (σ R₀))`, where `R₀` is the offspring mean of the naive
branching process for `n = 1` (`naiveR0 1 β σ μ F`), obtained by eliminating `β` through Eq. (9).

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Eq. (9) and the formula after it. -/
noncomputable def minorOutbreakProbOfR0 (R₀ σ μ : ℝ) : ℝ :=
  min 1 (1 / R₀ - μ * (R₀ - 1) / (σ * R₀))

end Domains.Biology.Epidemiology.BindingSiteBranchingProcess
