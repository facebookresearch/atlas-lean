/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.BindingSiteEpidemicProcess
public import MathlibExt.Probability.BranchingProcess.TotalProgeny

/-!
# The free-binding-site branching process for monogamous partnerships

Target statements from Lashari and Trapman's branching-process analysis of an SI epidemic on a
dynamic partnership network with one binding site per individual (`n = 1`):

* the free-site fraction `F = freeSiteFractionRoot ρ σ` is the unique positive solution of
  `ρ F² = σ (1 - F)` and an asymptotically stable equilibrium of the equation that the empirical
  free-site fraction follows as the population size `N → ∞` (Lemma 1, whose convergence statement
  is `freeSiteFraction_tendsto_solution`);
* the numbers `Y ∈ {0, 1, 2}` of new free binding sites that a free binding site of an infected
  individual produces have the law `offspringLaw`, which is a probability measure; the
  Galton–Watson process with this offspring law has mean offspring number `R̂₀` and is certain to
  die out exactly when `R̂₀ ≤ 1`;
* that process is asymptotically exact: in the epidemic chain started from one infected individual
  with a free binding site, the probability that fewer than `K` free binding sites of infected
  individuals are ever created tends, as `N → ∞`, to the probability that the Galton–Watson
  process has total progeny less than `K`, for every `K`; as a consequence, the probability of
  fewer than `K` of them is, as `N → ∞` and then `K → ∞`, the extinction probability of the
  process;
* its extinction probability is `q̂_φ`, in its two closed forms;
* for `R₀ > 1`, `q_φ = q̂_φ + μ² (R₀ - 1) / (σ (σ + μ) R₀) > q̂_φ`, where `q_φ` is the source's
  formula for the naive process.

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
  <https://doi.org/10.1007/s00285-017-1147-0>: Lemma 1 (Appendix A), Eqs. (1)–(5), (7)–(9) and the
  comparison of extinction probabilities in Section 3.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open MathlibExt.Probability

namespace WantedExt.Biology.Epidemiology.BindingSiteBranchingProcessWanted

open Domains.Biology.Epidemiology.BindingSiteBranchingProcess
open Domains.Biology.Epidemiology.BindingSiteEpidemicProcess

/-- **The free-site fraction is the unique positive solution of its equation.** For `ρ > 0` and
`σ > 0`, the free-site fraction `F = (-σ + √(σ² + 4ρσ)) / (2ρ)` (`freeSiteFractionRoot ρ σ`)
solves `ρ F² = σ (1 - F)`, and it is the only positive solution of this equation. The source
derives the equation from the requirement that the number of partners of an individual be
stationary when entrants have a `Bin(n, 1 - F)` number of partners; that derivation is not stated
here.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2, Eqs. (1) and (2). -/
theorem_wanted freeSiteFractionRoot_unique_pos_solution {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ρ * freeSiteFractionRoot ρ σ ^ 2 = σ * (1 - freeSiteFractionRoot ρ σ) ∧
      ∀ F : ℝ, 0 < F → ρ * F ^ 2 = σ * (1 - F) → F = freeSiteFractionRoot ρ σ

/-- **The free-site fraction is the stable equilibrium of its differential equation.** Let
`ρ > 0`, `σ > 0`, `μ > 0`, `F = freeSiteFractionRoot ρ σ` and `p_in = 1 - F`. Then `F` is an
equilibrium of `dφ/dt = freeSiteFractionDrift ρ σ μ p_in φ`
(`-ρ φ² + σ (1 - φ) - 2μ (p_in - (1 - φ))`), and it is asymptotically stable: for every `ε > 0`
there is a `δ > 0` such that every function `φ` that has, at each `t ≥ 0`, the derivative
`freeSiteFractionDrift ρ σ μ p_in (φ t)` within `[0, ∞)` (so it is differentiable on `(0, ∞)` and
from the right at `0`) and satisfies `|φ 0 - F| < δ` has `|φ t - F| < ε` for all `t ≥ 0` and
`φ t → F` as `t → ∞`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2, Lemma 1 and the
asymptotically stable equilibrium of its Eq. (3); stability in this sense is stated here. -/
theorem_wanted freeSiteFractionDrift_asymptotically_stable {ρ σ μ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) (hμ : 0 < μ) :
    freeSiteFractionDrift ρ σ μ (1 - freeSiteFractionRoot ρ σ) (freeSiteFractionRoot ρ σ) = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt φ
          (freeSiteFractionDrift ρ σ μ (1 - freeSiteFractionRoot ρ σ) (φ t)) (Ici 0) t) →
        |φ 0 - freeSiteFractionRoot ρ σ| < δ →
          (∀ t : ℝ, 0 ≤ t → |φ t - freeSiteFractionRoot ρ σ| < ε) ∧
            Tendsto φ atTop (𝓝 (freeSiteFractionRoot ρ σ))

/-- **The free-site fraction follows its differential equation as `N → ∞` (Lemma 1).** Let `p` be
positive rates and, for each expected population size `N`, `x₀ N` an initial state of the epidemic
chain (`Parameters.inputMeasure p N`) whose population size satisfies
`|N*(0) - N| ≤ N ^ (2/3)` for all large `N` and whose fraction of free binding sites
(`State.freeSiteFraction`) tends to `F₀`. Let `φ` have, at each `t ≥ 0`, the derivative
`freeSiteFractionDrift ρ σ μ p_in (φ t)` within `[0, ∞)` (with `p_in = p.pIn`) and `φ 0 = F₀`. Then
for every `T` and `ε > 0` the probability that the fraction of free binding sites of the chain,
started at `x₀ N`, differs from `φ t` by more than `ε` at some time `t ∈ [0, T]` tends to `0` as
`N → ∞`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2, Lemma 1 (on every bounded
interval with probability tending to `1`), and the initial conditions of its Appendix A:
`F_N(0) → F(0)` and Eq. (23), `|N*_N(0) - N| ≤ N^{2/3}`. -/
theorem_wanted freeSiteFraction_tendsto_solution
    (p : Parameters) (x₀ : ℕ → State) (F₀ : ℝ)
    (hpop : ∀ᶠ N : ℕ in atTop, |((x₀ N).population : ℝ) - N| ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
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

/-- **The source's naive formula exceeds the minor-outbreak probability.** For positive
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

/-- **The free-binding-site branching process is asymptotically exact.** Let `p` be positive rates
and, for each expected population size `N > 0`, let `π N` be a stationary distribution of the
partnership configurations (`Parameters.IsNetworkStationary`). Introduce the infection by infecting
one individual without a partner, that is one infected individual with a free binding site
(`seedInfection`). The free binding sites of infected individuals are the individuals of the
branching process of the source: each produces a number `Y ∈ {0, 1, 2}` of new ones, with law
`offspringLaw p.β p.σ p.μ F`, `F = freeSiteFractionRoot p.ρ p.σ`. Then for every `K`, the
probability that fewer than `K` free binding sites of infected individuals are ever created, the
seeded one included (`Parameters.probFewerThanFreeSites`), tends as `N → ∞` to the probability
`∑_{n < K} P(T = n)` that the Galton–Watson process with this offspring law has total progeny `T`
less than `K`; here `P(T = n)` is `GaltonWatson.hittingWeight` of the offspring probabilities with
one ancestor, by the hitting-time formula of `MathlibExt.Probability.GaltonWatson`. The total
progeny determines the offspring law.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2 (each free binding site
generates `Y` free binding sites independently of the others, the newborn ones being independent
copies, "which is why this description leads to a branching process approximation of the epidemic
spread which is asymptotically exact"). The source states this without a theorem or proof; reading
it as the convergence of the law of the number of free sites created, for each `K`, is this
statement's formalization. -/
theorem_wanted probFewerThanFreeSites_tendsto_totalProgeny (p : Parameters)
    (π : ℕ → PMF State) (hπ : ∀ N : ℕ, 0 < N → p.IsNetworkStationary N (π N)) (K : ℕ) :
    Tendsto (fun N : ℕ => p.probFewerThanFreeSites N (π N) K) atTop
      (𝓝 (∑ n ∈ Finset.range K, GaltonWatson.hittingWeight
        (fun j => (offspringLaw p.β p.σ p.μ (freeSiteFractionRoot p.ρ p.σ)).real {j}) 1 n))

/-- **Minor outbreaks of the epidemic chain approach the extinction probability.** In the
setting of `probFewerThanFreeSites_tendsto_totalProgeny`, the probability that fewer than `K` free
binding sites of infected individuals are ever created approaches, as `N → ∞` and then
`K → ∞`, the extinction probability of the Galton–Watson process with offspring law
`offspringLaw`: for every `ε > 0` there is `K₀` such that for every `K ≥ K₀` the two differ by less
than `ε` for all large enough `N`. By the statements below, the limit is `q̂_φ`
(`minorOutbreakProb`).

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2 (the extinction probability
of the approximating branching process is the probability of a minor outbreak starting from one
infected individual with a free binding site). The source does not state this as a theorem; the
reading with fewer than `K` created free binding sites is this statement's formalization. -/
theorem_wanted probFewerThanFreeSites_tendsto_extinctionProb (p : Parameters)
    (π : ℕ → PMF State) (hπ : ∀ N : ℕ, 0 < N → p.IsNetworkStationary N (π N)) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ N : ℕ in atTop,
      |p.probFewerThanFreeSites N (π N) K -
          GaltonWatson.extinctionProb
            (offspringLaw p.β p.σ p.μ (freeSiteFractionRoot p.ρ p.σ))| < ε

end WantedExt.Biology.Epidemiology.BindingSiteBranchingProcessWanted
