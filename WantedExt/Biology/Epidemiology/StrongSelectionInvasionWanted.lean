/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Strong-selection invasion probability of a mutant pathogen strain

Hosts immigrate at rate `λ n`, die naturally at rate `δ`, and strain `i` of `d` strains is
transmitted at rate `β i * S / N` per infected host, kills its host at the extra rate `α i` and
is cleared at rate `γ i`. The counts `(S, I₀, …, I_{d-1}, N)` of susceptible hosts, of hosts
infected with each strain, and of the whole population form a continuous-time Markov chain with
the transition rates the source's supplement tabulates; `IsEpidemicPath` writes it, as the source
does, through a random time change of independent unit-rate Poisson processes, one per transition
channel (`Channel`). `R₀ i = β i / (δ + α i + γ i)` is the basic reproduction number of strain
`i`, and `endemicSusceptible`, `endemicInfected`, `endemicTotal` are the densities of the state
where that strain alone is endemic.

`strong_selection_invasion` states the source's strong-selection invasion probability: two
strains, a resident (strain `0`) and a fitter mutant (strain `1`) with `R₀ 0 < R₀ 1`, `1 < R₀ 0`
and `α 1 < δ`; the resident starts at its endemic equilibrium and the mutant in `k` copies; then
there is `ε₀ > 0` such that for every `ε` with `0 < ε < ε₀` the probability that at some finite
time the resident is extinct and the scaled state is within `ε` of the mutant's endemic state
tends to `1 - (R₀ 0 / R₀ 1) ^ k`.

Conventions fixed here: the rates do not depend on the system size `n` (the source allows
`α i^{(n)} = α i + O(1/n)` and so on, as the page does not); the initial counts are deterministic,
as in the source; the deviation from an endemic state is measured in the `ℓ¹` norm, and `ε₀` is
in the units of that norm; the extinction of a strain is the event that its count vanishes at
some time, and that event is not assumed measurable, so its probability is an outer measure, as
in `Domains.Biology.Epidemiology.StochasticSIRKurtz`.

The source's three further strong-selection claims — a resident driven extinct by a mutant that
starts at a macroscopic density, Kendall's extinction probability for a resident away from
equilibrium, and its expansion near that equilibrium — are quoted in the `Source claims:`
paragraph of `strong_selection_invasion` and are not stated: the source leaves the extinction
event of the first two unspecified, while at every finite `n` each strain dies out with
probability one, and the constant of the third is not reproducible from the formulas the source
gives.

Sources: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, https://doi.org/10.1098/rsif.2018.0135; numbering as in the supplementary material of
arXiv:1711.09795: its model section with the table of transition rates, Propositions 3 and 4,
Definition 1 and Proposition 5.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.StrongSelectionInvasionWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-! ### The epidemic and its endemic states -/

/-- The basic reproduction number `R₀ = β / (δ + α + γ)` of a strain transmitted at rate `β`,
of virulence `α` and cleared at rate `γ`, in a host population of natural death rate `δ`.

Source: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, defined after Proposition 3 of its supplementary material (numbering as in
arXiv:1711.09795). -/
noncomputable def reproductionNumber (δ β α γ : ℝ) : ℝ := β / (δ + α + γ)

/-- The susceptible density `S^⋆ = λ (1 - α (R₀ - 1) / (β - α)) / (δ R₀)` of the state where the
strain of transmission rate `β`, virulence `α` and clearance rate `γ` alone is endemic. The
source prints it with the first strain's `α₁` and `β₁` for every strain; it is the strain's own
`α` and `β` that make the state a fixed point of the limit system.

Source: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, the single-strain equilibrium displayed before Definition 1 of its supplementary
material (numbering as in arXiv:1711.09795). -/
noncomputable def endemicSusceptible (lam δ β α γ : ℝ) : ℝ :=
  lam / (δ * reproductionNumber δ β α γ) *
    (1 - α * (reproductionNumber δ β α γ - 1) / (β - α))

/-- The infected density `I^⋆ = λ (R₀ - 1) / (β - α)` of the state where the strain of
transmission rate `β`, virulence `α` and clearance rate `γ` alone is endemic.

Source: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, the single-strain equilibrium displayed before Definition 1 of its supplementary
material (numbering as in arXiv:1711.09795). -/
noncomputable def endemicInfected (lam δ β α γ : ℝ) : ℝ :=
  lam * (reproductionNumber δ β α γ - 1) / (β - α)

/-- The total population density `N^⋆ = R₀ S^⋆` of the state where the strain of transmission
rate `β`, virulence `α` and clearance rate `γ` alone is endemic.

Source: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, the single-strain equilibrium displayed before Definition 1 of its supplementary
material (numbering as in arXiv:1711.09795). -/
noncomputable def endemicTotal (lam δ β α γ : ℝ) : ℝ :=
  reproductionNumber δ β α γ * endemicSusceptible lam δ β α γ

/-- The transition channels of the stochastic epidemic with `d` strains, one per line of the
source's table of transition rates.

Source: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, the model section of its supplementary material (numbering as in arXiv:1711.09795). -/
inductive Channel (d : ℕ) where
  /-- A new susceptible host arrives (rate `λ n`). -/
  | immigration : Channel d
  /-- A susceptible host dies (rate `δ S`). -/
  | susceptibleDeath : Channel d
  /-- A susceptible host is infected with strain `i` (rate `β i * S * I i / N`). -/
  | transmission : Fin d → Channel d
  /-- A host infected with strain `i` dies (rate `(δ + α i) * I i`). -/
  | infectedDeath : Fin d → Channel d
  /-- A host clears strain `i` and joins the recovered (rate `γ i * I i`). -/
  | clearance : Fin d → Channel d
  /-- A recovered host dies (rate `δ R`, where `R = N - S - ∑ i, I i`). -/
  | recoveredDeath : Channel d

/-- The internal clock of a channel at time `t` in the epidemic of system size `n`: the rate of
that channel integrated over `[0, t]`, truncated at `0` so that it can be fed to a counting
process indexed by `ℝ≥0`, as in `Domains.Biology.Epidemiology.StochasticSIRKurtz`. It is meant
for nonnegative rates and `t ≥ 0`; for `t < 0` the integral is `-∫ₜ⁰`, a non-integrable integrand
gives the integral `0`, and a negative integral gives `0`.

Source: introduced here, to write the random time change of `IsEpidemicPath`; the rates
integrated are those of the table of transition rates of T. L. Parsons, A. Lambert, T. Day and
S. Gandon, "Pathogen evolution in finite populations: slow and steady spreads the best", Journal
of The Royal Society Interface 15 (2018), 20180135. -/
noncomputable def channelClock {d : ℕ} (n : ℕ) (lam δ : ℝ) (β α γ : Fin d → ℝ)
    (S : ℝ → ℕ) (I : Fin d → ℝ → ℕ) (N : ℝ → ℕ) : Channel d → ℝ → ℝ≥0
  | .immigration, t => Real.toNNReal ((n : ℝ) * lam * t)
  | .susceptibleDeath, t => Real.toNNReal (∫ s in (0 : ℝ)..t, δ * (S s : ℝ))
  | .transmission i, t =>
      Real.toNNReal (∫ s in (0 : ℝ)..t, β i * (S s : ℝ) * (I i s : ℝ) / (N s : ℝ))
  | .infectedDeath i, t => Real.toNNReal (∫ s in (0 : ℝ)..t, (δ + α i) * (I i s : ℝ))
  | .clearance i, t => Real.toNNReal (∫ s in (0 : ℝ)..t, γ i * (I i s : ℝ))
  | .recoveredDeath, t =>
      Real.toNNReal (∫ s in (0 : ℝ)..t, δ * ((N s : ℝ) - (S s : ℝ) - ∑ i, (I i s : ℝ)))

/-- **One sample path of the stochastic epidemic** of system size `n` with `d` strains, in the
random time-change representation. Given counting paths `y : Channel d → ℝ≥0 → ℕ` — in the
intended use the paths of independent unit-rate Poisson processes, one per channel; nothing else
is required of them — the counts `S`, `I i` and `N` of susceptible hosts, of hosts infected with
strain `i`, and of the whole population satisfy, for `t ≥ 0` and in `ℝ`,

* `S t = S 0 + y immigration (λ n t) - y susceptibleDeath (∫₀ᵗ δ S) -
  ∑ i, y (transmission i) (∫₀ᵗ β i S I i / N)`,
* `I i t = I i 0 + y (transmission i) (∫₀ᵗ β i S I i / N) -
  y (infectedDeath i) (∫₀ᵗ (δ + α i) I i) - y (clearance i) (∫₀ᵗ γ i I i)`,
* `N t = N 0 + y immigration (λ n t) - y susceptibleDeath (∫₀ᵗ δ S) -
  ∑ i, y (infectedDeath i) (∫₀ᵗ (δ + α i) I i) - y recoveredDeath (∫₀ᵗ δ R)`,

the clocks being those of `channelClock` and `R = N - S - ∑ i, I i` the recovered count. The
counts are natural numbers, so they are nonnegative by construction, and the paths are required
to be measurable (a càdlàg path is), so that the clocks are genuine Lebesgue integrals.

Source: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, the section on the stochastic differential equation formulation of its supplementary
material (numbering as in arXiv:1711.09795); S. N. Ethier and T. G. Kurtz, *Markov Processes:
Characterization and Convergence*, Wiley (1986), ch. 6, §4. -/
structure IsEpidemicPath {d : ℕ} (n : ℕ) (lam δ : ℝ) (β α γ : Fin d → ℝ)
    (y : Channel d → ℝ≥0 → ℕ) (S : ℝ → ℕ) (I : Fin d → ℝ → ℕ) (N : ℝ → ℕ) : Prop where
  /-- The susceptible path is measurable. -/
  measurable_susceptible : Measurable S
  /-- Each infected path is measurable. -/
  measurable_infected : ∀ i, Measurable (I i)
  /-- The population path is measurable. -/
  measurable_total : Measurable N
  /-- Susceptibles arrive by immigration and leave by death and by infection. -/
  susceptible_eq : ∀ t, 0 ≤ t → (S t : ℝ) =
    (S 0 : ℝ) + (y .immigration (channelClock n lam δ β α γ S I N .immigration t) : ℝ)
      - (y .susceptibleDeath (channelClock n lam δ β α γ S I N .susceptibleDeath t) : ℝ)
      - ∑ i, (y (.transmission i)
          (channelClock n lam δ β α γ S I N (.transmission i) t) : ℝ)
  /-- Hosts infected with strain `i` arrive by transmission and leave by death and clearance. -/
  infected_eq : ∀ i, ∀ t, 0 ≤ t → (I i t : ℝ) =
    (I i 0 : ℝ) + (y (.transmission i)
        (channelClock n lam δ β α γ S I N (.transmission i) t) : ℝ)
      - (y (.infectedDeath i) (channelClock n lam δ β α γ S I N (.infectedDeath i) t) : ℝ)
      - (y (.clearance i) (channelClock n lam δ β α γ S I N (.clearance i) t) : ℝ)
  /-- The population grows by immigration and shrinks by the deaths of hosts of every kind. -/
  total_eq : ∀ t, 0 ≤ t → (N t : ℝ) =
    (N 0 : ℝ) + (y .immigration (channelClock n lam δ β α γ S I N .immigration t) : ℝ)
      - (y .susceptibleDeath (channelClock n lam δ β α γ S I N .susceptibleDeath t) : ℝ)
      - ∑ i, (y (.infectedDeath i)
          (channelClock n lam δ β α γ S I N (.infectedDeath i) t) : ℝ)
      - (y .recoveredDeath (channelClock n lam δ β α γ S I N .recoveredDeath t) : ℝ)

/-- The `ℓ¹` distance at time `t` between the scaled state `(S, I, N) / n` of the epidemic of
system size `n` and the state where strain `j` alone is endemic.

Source: introduced here, for the statement below; the source measures this deviation with a norm
on `ℝ^{d+2}`, in T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, Proposition 5 of its supplementary material (numbering as in arXiv:1711.09795). -/
noncomputable def equilibriumDist {d : ℕ} (n : ℕ) (lam δ : ℝ) (β α γ : Fin d → ℝ) (j : Fin d)
    (S : ℝ → ℕ) (I : Fin d → ℝ → ℕ) (N : ℝ → ℕ) (t : ℝ) : ℝ :=
  |(S t : ℝ) / n - endemicSusceptible lam δ (β j) (α j) (γ j)|
    + ∑ i, |(I i t : ℝ) / n - if i = j then endemicInfected lam δ (β j) (α j) (γ j) else 0|
    + |(N t : ℝ) / n - endemicTotal lam δ (β j) (α j) (γ j)|

/-! ### The theorem -/

/-- **Strong-selection invasion probability of a mutant pathogen strain** (Parsons, Lambert, Day
and Gandon 2018). Run the stochastic epidemic of system size `n` with two strains, a resident
(strain `0`) and a mutant (strain `1`), driven by independent unit-rate Poisson processes, one
per transition channel, from deterministic initial counts. Assume strong selection for the
mutant: `R₀ 0 < R₀ 1`, `1 < R₀ 0` and `α 1 < δ`. Assume further that the resident starts at its
endemic state, that is the scaled initial counts of susceptible hosts, of resident hosts and of
the population converge to `S^⋆`, `I^⋆` and `N^⋆` of the resident strain, and that the mutant
starts in `k` copies. Then there is `ε₀ > 0` such that for every `ε` with `0 < ε < ε₀`, the
probability that at some time the resident is extinct and the scaled state is within `ε` in `ℓ¹`
of the mutant's endemic state tends, as `n → ∞`, to `1 - (R₀ 0 / R₀ 1) ^ k`, the survival
probability of a linear birth-and-death process started from `k` individuals with birth rate
`β 1 / R₀ 0` and death rate `δ + α 1 + γ 1`.

The extinction of a strain is the event that its count vanishes at some time; the event above is
not assumed measurable, so its probability is an outer measure. The restriction to small `ε` is
this statement's: the source states the limit for any `ε > 0`, and that fails for a large one,
because at every finite `n` both strains die out with probability one and the epidemic then
returns to disease-free states, which lie within such an `ε` of the mutant's endemic state; the
source's proof fixes `ε` small, where the event forces the mutant to reach a positive fraction of
the hosts. The source takes `k` a positive integer (`_hk`), which the statement does not need:
for `k = 0` the mutant never appears, so for small `ε` the event is empty and both sides are `0`.

Source claims: For two strains with `R₀,₂ > R₀,₁`: "[Macroscopic initial frequencies] If
`Ī₂⁽ⁿ⁾(0) → I₂(0) > 0`, then strain 1 will go extinct with high probability." (Proposition 5(i)
of the supplementary material). "Consider a single individual infected with strain 2 entering a
population where strain 1 is endemic but not necessarily at equilibrium. Then, as `n → ∞`, the
probability strain 2 dies out is `q = J / (1 + J)`, where
`J := ∫₀^∞ e^{-∫₀ˢ β₂ S(u)/N(u) - (δ+α₂+γ₂) du} (δ+α₂+γ₂) ds`. More generally, if strain 2 is
initially in `k` copies, the probability strain 2 fixes is asymptotic to `1 - qᵏ`."
(Corollary 1, with `S` and `N` the deterministic trajectory of the resident). "Set
`Λ := β₂ (1/R₀,₁ - 1/R₀,₂)`. Then the expansion of the invasion probability `1 - q` in the
initial deviation `ε` to endemic equilibrium of strain 1 is given by
`1 - q = 1 - R₀,₁/R₀,₂ - ε (1 - R₀,₁/R₀,₂)² K (R₀,₁ Λ s(0) - Λ n(0) - (β₁ - α₁) i₁(0)) + O(ε²)`"
for an explicit constant `K`, where the resident starts at `S(0) = S^⋆ + ε s(0)`,
`I₁(0) = I₁^⋆ + ε i₁(0)`, `N(0) = N^⋆ + ε n(0)` and one mutant host enters (Proposition 6). The
first two claims do not say which extinction event they mean, while at every finite `n` each
strain dies out with probability one; the source argues its Corollary 1 "mutatis mutandis" from
its proof of Proposition 5 and refers to Parsons (2012), a PhD thesis, for the details; and the
constant of the third is not reproducible from the formulas the source gives.

Source: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution in finite
populations: slow and steady spreads the best", Journal of The Royal Society Interface 15 (2018),
20180135, https://doi.org/10.1098/rsif.2018.0135, Definition 1 and Proposition 5(ii) of its
supplementary material (numbering as in arXiv:1711.09795). -/
theorem_wanted strong_selection_invasion
    (lam δ : ℝ) (β α γ : Fin 2 → ℝ) (hlam : 0 < lam) (hδ : 0 < δ)
    (hα : ∀ i, 0 ≤ α i) (hγ : ∀ i, 0 ≤ γ i)
    (R₁ R₂ : ℝ) (hR₁ : R₁ = reproductionNumber δ (β 0) (α 0) (γ 0))
    (hR₂ : R₂ = reproductionNumber δ (β 1) (α 1) (γ 1))
    (hstrong : R₁ < R₂) (hresident : 1 < R₁) (hvirulence : α 1 < δ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S Npop : ℕ → ℝ → Ω → ℕ) (I : ℕ → Fin 2 → ℝ → Ω → ℕ) (y : ℕ → Channel 2 → ℝ≥0 → Ω → ℕ)
    (hy : ∀ n c, IsPoissonProcess (y n c) 1 P)
    (hindep : ∀ n, iIndepFun (fun (c : Channel 2) (ω : Ω) (t : ℝ≥0) => y n c t ω) P)
    (hpath : ∀ n, ∀ᵐ ω ∂P, IsEpidemicPath n lam δ β α γ (fun c t => y n c t ω)
      (fun t => S n t ω) (fun i t => I n i t ω) (fun t => Npop n t ω))
    (S₀ N₀ : ℕ → ℕ) (I₀ : ℕ → Fin 2 → ℕ) (hhosts : ∀ n, S₀ n + ∑ i, I₀ n i ≤ N₀ n)
    (hS₀ : ∀ n, ∀ᵐ ω ∂P, S n 0 ω = S₀ n) (hI₀ : ∀ n i, ∀ᵐ ω ∂P, I n i 0 ω = I₀ n i)
    (hN₀ : ∀ n, ∀ᵐ ω ∂P, Npop n 0 ω = N₀ n)
    (hSinit : Tendsto (fun n : ℕ => (S₀ n : ℝ) / n) atTop
      (𝓝 (endemicSusceptible lam δ (β 0) (α 0) (γ 0))))
    (hIinit : Tendsto (fun n : ℕ => (I₀ n 0 : ℝ) / n) atTop
      (𝓝 (endemicInfected lam δ (β 0) (α 0) (γ 0))))
    (hNinit : Tendsto (fun n : ℕ => (N₀ n : ℝ) / n) atTop
      (𝓝 (endemicTotal lam δ (β 0) (α 0) (γ 0))))
    (k : ℕ) (_hk : 0 < k) (hmutant : ∀ n, I₀ n 1 = k) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Tendsto (fun n => P.real {ω | ∃ t, 0 ≤ t ∧ I n 0 t ω = 0 ∧
          equilibriumDist n lam δ β α γ 1 (fun u => S n u ω) (fun i u => I n i u ω)
            (fun u => Npop n u ω) t < ε}) atTop (𝓝 (1 - (R₁ / R₂) ^ k))

end WantedExt.Biology.Epidemiology.StrongSelectionInvasionWanted
