/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# The sigma rule in a well-mixed population

Two strategies `A` and `B` play a game with payoffs `R` (`A` against `A`), `S` (`A` against
`B`), `T` (`B` against `A`) and `P` (`B` against `B`) in a well-mixed population of `N`
individuals: each individual plays every other one, and its payoff is the total over these
`N - 1` games. Its fitness is `1 + w · payoff`. Reproduction is subject to mutation: with
probability `u` the offspring adopts a strategy drawn uniformly from `A` and `B`, and otherwise
the parent's strategy. The state is the number `i ∈ {0, …, N}` of `A`-players, the frequency of
`A` in state `i` is `i / N`, and the transition matrix at selection intensity `w` is
`Q (wR, wS, wT, wP)`, as in the abstract chain of
`Domains.Biology.Ecology.StructuredPopulationSigmaRule`.

* Under death–birth updating (`deathBirthMatrix`), a uniformly chosen individual dies and the
  other `N - 1` individuals compete for its place in proportion to their fitness, with the
  payoffs of the current state.
* Under birth–death updating (`birthDeathMatrix`), an individual is chosen to reproduce in
  proportion to its fitness, and its offspring replaces a uniformly chosen one of the other
  `N - 1` individuals.

For `0 < u < 1`, the statements `deathBirth_sigma` (for `N ≥ 3`) and `birthDeath_sigma` (for
`N ≥ 2`) say that the derivative at `w = 0` of the average frequency of `A` in the stationary
distribution is a positive multiple of `σ R + S - T - σ P`, with `σ = (N - 2) / N`.

## References

* C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, *Strategy selection in structured
  populations*, J. Theor. Biol. 259 (2009) 570–581, numbering of the PubMed Central author
  manuscript PMC2710410 (the version read): Section 2, Section 5.1 and Eq. (22), and Section 5.2.
-/

@[expose] public section

open Filter Topology Matrix

namespace WantedExt.Biology.Ecology.WellMixedSigmaRuleWanted

/-- **Payoff of an `A`-player in a well-mixed population.** For payoffs `g = (R, S, T, P)`, in a
population of `N` individuals of which `i` play `A`, an `A`-player plays the other `i - 1`
`A`-players and the `N - i` `B`-players and gets the total payoff `R (i - 1) + S (N - i)`.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 2 (the payoff of an
individual) and Section 5.1 (each individual interacts with all other `N - 1` individuals). -/
def payoffA (N : ℕ) (g : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  g 0 * ((i : ℝ) - 1) + g 1 * ((N : ℝ) - i)

/-- **Payoff of a `B`-player in a well-mixed population.** For payoffs `g = (R, S, T, P)`, in a
population of `N` individuals of which `i` play `A`, a `B`-player plays the `i` `A`-players and
the other `N - i - 1` `B`-players and gets the total payoff `T i + P (N - i - 1)`.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 2 (the payoff of an
individual) and Section 5.1 (each individual interacts with all other `N - 1` individuals). -/
def payoffB (N : ℕ) (g : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  g 2 * i + g 3 * ((N : ℝ) - i - 1)

/-- **Up step of death–birth updating in a well-mixed population.** In state `i`, the
probability that the number of `A`-players rises by one: a `B`-player dies, with probability
`(N - i) / N`, and the `i` `A`-players and the other `N - i - 1` `B`-players compete for its place
in proportion to their fitness, `1 + payoffA` and `1 + payoffB`; the offspring is an `A`-player
with probability `1 - u / 2` if its parent is one, and `u / 2` otherwise.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 2 (fitness and
mutation) and Section 5.2 (death–birth updating). -/
noncomputable def deathBirthUp (N : ℕ) (u : ℝ) (g : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  ((N : ℝ) - i) / N *
    ((i * (1 + payoffA N g i) * (1 - u / 2) +
        ((N : ℝ) - i - 1) * (1 + payoffB N g i) * (u / 2)) /
      (i * (1 + payoffA N g i) + ((N : ℝ) - i - 1) * (1 + payoffB N g i)))

/-- **Down step of death–birth updating in a well-mixed population.** In state `i`, the
probability that the number of `A`-players falls by one: an `A`-player dies, with probability
`i / N`, and the other `i - 1` `A`-players and the `N - i` `B`-players compete for its place in
proportion to their fitness, `1 + payoffA` and `1 + payoffB`; the offspring is a `B`-player with
probability `1 - u / 2` if its parent is one, and `u / 2` otherwise.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 2 (fitness and
mutation) and Section 5.2 (death–birth updating). -/
noncomputable def deathBirthDown (N : ℕ) (u : ℝ) (g : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) / N *
    ((((i : ℝ) - 1) * (1 + payoffA N g i) * (u / 2) +
        ((N : ℝ) - i) * (1 + payoffB N g i) * (1 - u / 2)) /
      (((i : ℝ) - 1) * (1 + payoffA N g i) + ((N : ℝ) - i) * (1 + payoffB N g i)))

/-- **Up step of birth–death updating in a well-mixed population.** In state `i`, the
probability that the number of `A`-players rises by one: an individual is chosen to reproduce in
proportion to its fitness, `1 + payoffA` or `1 + payoffB`; its offspring is an `A`-player with
probability `1 - u / 2` if the parent is one, and `u / 2` otherwise, and replaces a uniformly
chosen one of the other `N - 1` individuals, which must be a `B`-player.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 2 (fitness and
mutation) and Section 5.2 (birth–death updating). -/
noncomputable def birthDeathUp (N : ℕ) (u : ℝ) (g : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  (i * (1 + payoffA N g i) * (1 - u / 2) * ((N : ℝ) - i) +
      ((N : ℝ) - i) * (1 + payoffB N g i) * (u / 2) * ((N : ℝ) - i - 1)) /
    ((i * (1 + payoffA N g i) + ((N : ℝ) - i) * (1 + payoffB N g i)) * ((N : ℝ) - 1))

/-- **Down step of birth–death updating in a well-mixed population.** In state `i`, the
probability that the number of `A`-players falls by one: an individual is chosen to reproduce in
proportion to its fitness, `1 + payoffA` or `1 + payoffB`; its offspring is a `B`-player with
probability `1 - u / 2` if the parent is one, and `u / 2` otherwise, and replaces a uniformly
chosen one of the other `N - 1` individuals, which must be an `A`-player.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 2 (fitness and
mutation) and Section 5.2 (birth–death updating). -/
noncomputable def birthDeathDown (N : ℕ) (u : ℝ) (g : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  (i * (1 + payoffA N g i) * (u / 2) * ((i : ℝ) - 1) +
      ((N : ℝ) - i) * (1 + payoffB N g i) * (1 - u / 2) * i) /
    ((i * (1 + payoffA N g i) + ((N : ℝ) - i) * (1 + payoffB N g i)) * ((N : ℝ) - 1))

/-- **Death–birth updating in a well-mixed population.** The transition matrix on the numbers
`0, …, N` of `A`-players, for payoffs `g` (already multiplied by the selection intensity) and
mutation probability `u`: the birth–death chain with up steps `deathBirthUp` and down steps
`deathBirthDown`.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 2 and Sections 5.1
and 5.2. -/
noncomputable def deathBirthMatrix (N : ℕ) (u : ℝ) (g : Fin 4 → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (MathlibExt.Probability.BirthDeathChain.prob (deathBirthUp N u g)
    (deathBirthDown N u g) N)

/-- **Birth–death updating in a well-mixed population.** The transition matrix on the numbers
`0, …, N` of `A`-players, for payoffs `g` (already multiplied by the selection intensity) and
mutation probability `u`: the birth–death chain with up steps `birthDeathUp` and down steps
`birthDeathDown`.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 2 and Sections 5.1
and 5.2. -/
noncomputable def birthDeathMatrix (N : ℕ) (u : ℝ) (g : Fin 4 → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (MathlibExt.Probability.BirthDeathChain.prob (birthDeathUp N u g)
    (birthDeathDown N u g) N)

/-- **Frequency of `A`.** In the state with `i` `A`-players out of `N`, the frequency `i / N`. -/
noncomputable def frequencyA (N : ℕ) (i : Fin (N + 1)) : ℝ := (i : ℝ) / N

/-- **Sigma rule for death–birth updating in a well-mixed population.** Let `N ≥ 3` and
`0 < u < 1`. There is `c > 0` such that for all payoffs `R, S, T, P` and every family `κ_w` of
stationary distributions of `deathBirthMatrix N u (wR, wS, wT, wP)` near `w = 0`, the average
frequency `κ_w ⬝ᵥ frequencyA N` of `A` has derivative `c (σ R + S - T - σ P)` at `w = 0`, with
`σ = (N - 2) / N`. So `A` is favoured under weak selection, in the sense of a positive
derivative, if and only if `σ R + S > T + σ P`.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 5.1, Eq. (22) (for
death–birth and birth–death updating, weak selection and any mutation rate, `σ = (N - 2) / N`),
with the model of Section 2 and the update rule of Section 5.2. The source states Eq. (22)
without proof and without a range of `N`, and does not say whether the competitors' payoffs
include their game with the individual that dies. -/
theorem_wanted deathBirth_sigma {N : ℕ} (hN : 3 ≤ N) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R S T P : ℝ) (κ : ℝ → Fin (N + 1) → ℝ),
      (∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
        κ w ᵥ* deathBirthMatrix N u ![w * R, w * S, w * T, w * P] = κ w) →
      HasDerivAt (fun w => κ w ⬝ᵥ frequencyA N)
        (c * (((N : ℝ) - 2) / N * R + S - T - ((N : ℝ) - 2) / N * P)) 0

/-- **Sigma rule for birth–death updating in a well-mixed population.** Let `N ≥ 2` and
`0 < u < 1`. There is `c > 0` such that for all payoffs `R, S, T, P` and every family `κ_w` of
stationary distributions of `birthDeathMatrix N u (wR, wS, wT, wP)` near `w = 0`, the average
frequency `κ_w ⬝ᵥ frequencyA N` of `A` has derivative `c (σ R + S - T - σ P)` at `w = 0`, with
`σ = (N - 2) / N`. So `A` is favoured under weak selection, in the sense of a positive
derivative, if and only if `σ R + S > T + σ P`; for `N = 2` this is `S > T`.

Source: C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009)
570–581, numbering of the PubMed Central author manuscript PMC2710410: Section 5.1, Eq. (22) (for
death–birth and birth–death updating, weak selection and any mutation rate, `σ = (N - 2) / N`),
with the model of Section 2 and the update rule of Section 5.2. The source states Eq. (22)
without proof and without a range of `N`. -/
theorem_wanted birthDeath_sigma {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R S T P : ℝ) (κ : ℝ → Fin (N + 1) → ℝ),
      (∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
        κ w ᵥ* birthDeathMatrix N u ![w * R, w * S, w * T, w * P] = κ w) →
      HasDerivAt (fun w => κ w ⬝ᵥ frequencyA N)
        (c * (((N : ℝ) - 2) / N * R + S - T - ((N : ℝ) - 2) / N * P)) 0

end WantedExt.Biology.Ecology.WellMixedSigmaRuleWanted
