/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.BindingSiteEpidemicProcess

/-!
# The exact free-binding-site branching process for monogamous partnerships

Target statements from Lashari and Trapman's branching-process analysis of an SI epidemic on a
dynamic partnership network with one binding site per individual (`n = 1`):

* the free-site fraction `F = freeSiteFractionRoot ρ σ` solves `ρ F² = σ (1 - F)` and is the
  stable equilibrium of the equation for the empirical free-site fraction, which the fraction
  follows as the population size `N → ∞` (Lemma 1);
* the number `Y` of new free binding sites that one free binding site of an infected individual
  produces has the law `offspringLaw`, which is a probability measure; the Galton–Watson process
  with this offspring law has mean offspring number `R̂₀` and is certain to die out exactly when
  `R̂₀ ≤ 1`;
* its extinction probability is the minor-outbreak probability `q̂_φ`, in its two closed forms;
* for `R₀ > 1`, `q_φ = q̂_φ + μ² (R₀ - 1) / (σ (σ + μ) R₀) > q̂_φ`, where `q_φ` is the source's
  formula for the naive process;
* the process is asymptotically exact as `N → ∞`: from one infected individual with a free
  binding site in a stationary network, the probability that fewer than `K` individuals are ever
  infected tends, as `N → ∞` and then `K → ∞`, to the extinction probability of this process.

The definitions come from `Domains.Biology.Epidemiology.BindingSiteBranchingProcess` (formulas)
and `Domains.Biology.Epidemiology.BindingSiteEpidemicProcess` (the finite-population chain).
Not stated here: the `n > 1` and `n = ∞` models; the naive branching process itself (its offspring
law, the identification of `R₀` and `q_φ` with its offspring mean and extinction probability, and
that it is not asymptotically exact), of which only the source's formulas `naiveR0` and
`naiveMinorOutbreakProb` appear; and the derivation of the free-site fraction from the stationarity
of the number of partners of an individual.

## References

* A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic partnership
  network*, Journal of Mathematical Biology 76(1) (2018) 265–294,
  <https://doi.org/10.1007/s00285-017-1147-0>: Lemma 1, Eqs. (1)–(5), (7)–(9) and the comparison
  of extinction probabilities in Section 3.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open MathlibExt.Probability

namespace WantedExt.Biology.Epidemiology.BindingSiteBranchingProcess

open Domains.Biology.Epidemiology.BindingSiteBranchingProcess
open Domains.Biology.Epidemiology.BindingSiteEpidemicProcess

/-- **Stationary free-site fraction.** For `ρ > 0` and `σ > 0`, the free-site fraction
`F = (-σ + √(σ² + 4ρσ)) / (2ρ)` (`freeSiteFractionRoot ρ σ`) solves `ρ F² = σ (1 - F)`, and it is
the only positive solution of this equation: the stationarity of the number of partners of an
individual requires `F = 1 - p_in` to solve `ρ F² = σ (1 - F)`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2, Eqs. (1) and (2). -/
theorem_wanted freeSiteFractionRoot_unique_pos_solution {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ρ * freeSiteFractionRoot ρ σ ^ 2 = σ * (1 - freeSiteFractionRoot ρ σ) ∧
      ∀ F : ℝ, 0 < F → ρ * F ^ 2 = σ * (1 - F) → F = freeSiteFractionRoot ρ σ

/-- **The free-site fraction is the stable equilibrium of its differential equation.** Let
`ρ > 0`, `σ > 0`, `μ ≥ 0`, `F = freeSiteFractionRoot ρ σ` and `p_in = 1 - F`. Then `F` is an
equilibrium of `dφ/dt = freeSiteFractionDrift ρ σ μ p_in φ`
(`-ρ φ² + σ (1 - φ) - 2μ (p_in - (1 - φ))`), and it is asymptotically stable: for every `ε > 0`
there is a `δ > 0` such that every solution `φ` on `[0, ∞)` (with a right derivative at each
`t ≥ 0`) with `|φ 0 - F| < δ` has `|φ t - F| < ε` for all `t ≥ 0` and `φ t → F` as `t → ∞`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2, Lemma 1 and the
asymptotically stable equilibrium of its Eq. (3); stability in this sense is stated here. -/
theorem_wanted freeSiteFractionDrift_asymptotically_stable {ρ σ μ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) (hμ : 0 ≤ μ) :
    freeSiteFractionDrift ρ σ μ (1 - freeSiteFractionRoot ρ σ) (freeSiteFractionRoot ρ σ) = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt φ
          (freeSiteFractionDrift ρ σ μ (1 - freeSiteFractionRoot ρ σ) (φ t)) (Ici 0) t) →
        |φ 0 - freeSiteFractionRoot ρ σ| < δ →
          (∀ t : ℝ, 0 ≤ t → |φ t - freeSiteFractionRoot ρ σ| < ε) ∧
            Tendsto φ atTop (𝓝 (freeSiteFractionRoot ρ σ))

/-- **The free-site fraction follows its differential equation as `N → ∞` (Lemma 1).** Let `p` be
positive rates and, for each expected population size `N`, `x₀ N` an initial state of the epidemic
chain (`Parameters.inputMeasure p N`) whose population size divided by `N` tends to `1` and whose
fraction of free binding sites (`State.freeSiteFraction`) tends to `F₀`. Let `φ` solve
`φ' = freeSiteFractionDrift ρ σ μ p_in φ` on `[0, ∞)` (with a right derivative at each `t ≥ 0`)
with `φ 0 = F₀`, where `p_in = p.pIn`. Then for every `T` and `ε > 0` the probability that the
fraction of free binding sites of the chain, started at `x₀ N`, differs from `φ t` by more than
`ε` at some time `t ∈ [0, T]` tends to `0` as `N → ∞`. The condition on the population size is
the source's use of `N*(t) / N → 1`, which closes the equation for the fraction.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2, Lemma 1 (on every bounded
interval with probability tending to `1`). The initial conditions are not spelled out in the
source; they are made explicit here. -/
theorem_wanted freeSiteFraction_tendsto_solution
    (p : Parameters) (x₀ : ℕ → State) (F₀ : ℝ)
    (hpop : Tendsto (fun N : ℕ => ((x₀ N).population : ℝ) / N) atTop (𝓝 1))
    (hfree : Tendsto (fun N : ℕ => (x₀ N).freeSiteFraction) atTop (𝓝 F₀))
    (φ : ℝ → ℝ) (hφ₀ : φ 0 = F₀)
    (hφ : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt φ
      (freeSiteFractionDrift p.ρ p.σ p.μ p.pIn (φ t)) (Ici 0) t)
    (T ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (p.inputMeasure N).real
      {ω | ∃ t ∈ Icc 0 T, ε < |(p.stateAt N (x₀ N) ω t).freeSiteFraction - φ t|})
      atTop (𝓝 0)

/-- **The offspring law of the free-binding-site process is a probability measure.** For positive
rates `ρ`, `σ`, `μ`, `β` and `F = freeSiteFractionRoot ρ σ`, the three values `P(Y = 0)`,
`P(Y = 1)`, `P(Y = 2)` of `offspringLaw β σ μ F` are nonnegative (they sum to `1`), so the
measure is a probability measure on `{0, 1, 2}`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2, Eq. (7). -/
theorem_wanted isProbabilityMeasure_offspringLaw {ρ σ μ β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hβ : 0 < β) :
    IsProbabilityMeasure (offspringLaw β σ μ (freeSiteFractionRoot ρ σ))

/-- **The offspring mean of the Galton–Watson process is `R̂₀`.** For positive rates `ρ`, `σ`,
`μ`, `β` and `F = freeSiteFractionRoot ρ σ`, the mean offspring number
`E Y = ∑ k P(Y = k) k` of `offspringLaw β σ μ F` (`GaltonWatson.mean`) is
`R̂₀ = offspringMeanFormula β σ μ F`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2, Eq. (8). -/
theorem_wanted mean_offspringLaw {ρ σ μ β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hβ : 0 < β) :
    GaltonWatson.mean (offspringLaw β σ μ (freeSiteFractionRoot ρ σ)) =
      ENNReal.ofReal (offspringMeanFormula β σ μ (freeSiteFractionRoot ρ σ))

/-- **`R̂₀` is the threshold parameter.** For positive rates `ρ`, `σ`, `μ`, `β` and
`F = freeSiteFractionRoot ρ σ`, the Galton–Watson process with offspring law
`offspringLaw β σ μ F` dies out with probability `1` if and only if `R̂₀ ≤ 1`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2 (`R̂₀` as a threshold
parameter). The equivalence is the classical threshold of Galton–Watson processes. -/
theorem_wanted extinctionProb_offspringLaw_eq_one_iff {ρ σ μ β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hβ : 0 < β) :
    GaltonWatson.extinctionProb (offspringLaw β σ μ (freeSiteFractionRoot ρ σ)) = 1 ↔
      offspringMeanFormula β σ μ (freeSiteFractionRoot ρ σ) ≤ 1

/-- **The minor-outbreak probability is the extinction probability.** For positive rates `ρ`,
`σ`, `μ`, `β` and `F = freeSiteFractionRoot ρ σ`, the extinction probability of the
Galton–Watson process with offspring law `offspringLaw β σ μ F` is
`q̂_φ = min 1 (μ (σ + 2μ) (σ + μ + (β + μ) F) / (σ β (σ + μ) (1 - F)))`
(`minorOutbreakProb`).

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2 (the minimal root of
`q = P(Y = 0) + P(Y = 1) q + P(Y = 2) q²`). -/
theorem_wanted extinctionProb_offspringLaw_eq_minorOutbreakProb {ρ σ μ β : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) (hμ : 0 < μ) (hβ : 0 < β) :
    GaltonWatson.extinctionProb (offspringLaw β σ μ (freeSiteFractionRoot ρ σ)) =
      minorOutbreakProb β σ μ (freeSiteFractionRoot ρ σ)

/-- **The minor-outbreak probability through `R₀`.** For positive rates `ρ`, `σ`, `μ`, `β` and
`F = freeSiteFractionRoot ρ σ`, with `R₀ = naiveR0 1 β σ μ F` the offspring mean of the naive
process for `n = 1`, the minor-outbreak probability `q̂_φ` (`minorOutbreakProb β σ μ F`) equals
`min 1 (1 / R₀ - μ (R₀ - 1) / (σ R₀))` (`minorOutbreakProbOfR0`), by eliminating `β` through
Eq. (9).

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2, Eq. (9) and the formula
after it. -/
theorem_wanted minorOutbreakProb_eq_minorOutbreakProbOfR0 {ρ σ μ β : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) (hμ : 0 < μ) (hβ : 0 < β) :
    minorOutbreakProb β σ μ (freeSiteFractionRoot ρ σ) =
      minorOutbreakProbOfR0 (naiveR0 1 β σ μ (freeSiteFractionRoot ρ σ)) σ μ

/-- **Ignoring the dependence overestimates the probability of a minor outbreak.** For positive
rates `ρ`, `σ`, `μ`, `β`, `F = freeSiteFractionRoot ρ σ` and `R₀ = naiveR0 1 β σ μ F > 1`, with
`q_φ = naiveMinorOutbreakProb R₀ σ μ` the source's formula for the extinction probability of the
naive process (the process itself is not defined here) and `q̂_φ` the minor-outbreak probability
`minorOutbreakProb β σ μ F`:
`q_φ = q̂_φ + μ² (R₀ - 1) / (σ (σ + μ) R₀)`, and hence `q̂_φ < q_φ`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2 (comparison of `q_φ` and
`q̂_φ`, with Eq. (5)). -/
theorem_wanted naiveMinorOutbreakProb_eq_add_of_one_lt_naiveR0 {ρ σ μ β : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) (hμ : 0 < μ) (hβ : 0 < β)
    (hR : 1 < naiveR0 1 β σ μ (freeSiteFractionRoot ρ σ)) :
    naiveMinorOutbreakProb (naiveR0 1 β σ μ (freeSiteFractionRoot ρ σ)) σ μ =
        minorOutbreakProb β σ μ (freeSiteFractionRoot ρ σ) +
          μ ^ 2 * (naiveR0 1 β σ μ (freeSiteFractionRoot ρ σ) - 1) /
            (σ * (σ + μ) * naiveR0 1 β σ μ (freeSiteFractionRoot ρ σ)) ∧
      minorOutbreakProb β σ μ (freeSiteFractionRoot ρ σ) <
        naiveMinorOutbreakProb (naiveR0 1 β σ μ (freeSiteFractionRoot ρ σ)) σ μ

/-- **The free-binding-site branching process is asymptotically exact.** Let `p` be positive
rates and, for each expected population size `N`, let `π N` be a stationary distribution of the
partnership configurations (`Parameters.IsNetworkStationary`). Introduce the infection by
infecting one individual without a partner, that is one infected individual with a free binding
site (`seedInfection`). Then the probability that fewer than `K` individuals are ever infected
(`Parameters.noOutbreakProbability`) approaches, as `N → ∞` and then `K → ∞`, the extinction
probability of the Galton–Watson process with offspring law `offspringLaw`: for every `ε > 0`
there is `K₀` such that for every `K ≥ K₀` the two differ by less than `ε` for all large enough
`N`. By the statements above, the limit is the minor-outbreak probability `q̂_φ`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2 (the branching process
is asymptotically exact, and its extinction probability is the probability of a minor outbreak
starting from one infected individual with a free binding site). The source does not state
asymptotic exactness as a theorem with a proof; reading it as convergence of the outbreak
probabilities to the extinction probability, in the order `N → ∞` then `K → ∞`, is this
statement's formalization. -/
theorem_wanted noOutbreakProbability_tendsto_extinctionProb (p : Parameters)
    (π : ℕ → PMF State) (hπ : ∀ N : ℕ, 0 < N → p.IsNetworkStationary N (π N)) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ N : ℕ in atTop,
      |p.noOutbreakProbability N (π N) K -
          GaltonWatson.extinctionProb
            (offspringLaw p.β p.σ p.μ (freeSiteFractionRoot p.ρ p.σ))| < ε

end WantedExt.Biology.Epidemiology.BindingSiteBranchingProcess
