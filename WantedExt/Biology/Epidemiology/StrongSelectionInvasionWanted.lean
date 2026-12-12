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
the transition rates the source's supplement tabulates; `IsEpidemicPath` writes it, as it does,
through a random time change of independent unit-rate Poisson processes, one per transition
channel (`Channel`). `R₀ i = β i / (δ + α i + γ i)` is the basic reproduction number of strain
`i`, and `endemicSusceptible`, `endemicInfected`, `endemicTotal` are the densities at the
equilibrium where that strain alone is endemic.

Under strong selection — here two strains with `R₀ 0 < R₀ 1`, `1 < R₀ 0` and `α 0 < δ`, the
resident being strain `0` and the mutant strain `1` — the source's Proposition 3 (its Theorem
2.2 of Kurtz 1978) has the scaled counts converge almost surely, uniformly on compact time
intervals, to the solution of `Ṡ = λ - (∑ i, β i I i / N + δ) S`,
`İ i = (β i S / N - (δ + α i + γ i)) I i`, `Ṅ = λ - δ N - ∑ i, α i I i`, and its Proposition 4
has the resident equilibrium globally asymptotically stable from every state with a positive
resident density. Those two facts are the setting; the statement below is the source's strong
selection result itself, in the four parts of the page it states:

1. a mutant starting at a macroscopic density drives the resident extinct with probability
   tending to one;
2. from the resident equilibrium, `k` mutant copies take over with probability tending to
   `1 - (R₀ 0 / R₀ 1) ^ k`, the system reaching the mutant equilibrium;
3. with the resident away from equilibrium, the mutant is a birth-and-death process in the
   environment the resident sets, and Kendall's formula gives the limiting extinction
   probability `q = J / (1 + J)` for one copy, `q ^ k` for `k`;
4. near the resident equilibrium, the invasion probability of a single mutant expands to first
   order in the size `ε` of the initial deviation.

Conventions fixed here: the rates do not depend on the system size `n` (the source allows
`α i^{(n)} = α i + O(1/n)` and so on, as the page does not); the initial counts are
deterministic, as in the source; the deviation from an equilibrium is measured in the `ℓ¹` norm
(the statements quantify over all `ε > 0`, so the choice of norm among the equivalent norms of
`ℝ^{d+2}` does not matter); extinction of a strain is the event that its count vanishes at some
time, and fixation of the mutant the complement of its extinction; those events are not assumed
measurable, so their probabilities are outer measures, as in
`MathlibExt.Biology.Epidemiology.StochasticSIR`; and `q` of part 4 is the limiting extinction
probability of part 3, as a function of `ε`. The source prints the equilibrium density
`S^{⋆,i} = λ (1 - α₁ (R₀ i - 1) / (β₁ - α₁)) / (δ R₀ i)` with the resident's `α₁` and `β₁` for
every strain `i`; it is the strain's own `α i` and `β i` that make it a fixed point of the
system above, and `endemicSusceptible` takes those, which agrees with the source wherever the
source uses it.

Sources: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution: slow and steady
spreads the best", Journal of The Royal Society Interface 15 (2018), 20180135,
https://doi.org/10.1098/rsif.2018.0135; numbering as in the supplementary material of
arXiv:1711.09795: its model section with the table of transition rates, Propositions 3 and 4,
Definition 1, Proposition 5 (parts 1 and 2), Theorem 1 and Corollary 1 (part 3), and
Proposition 6 (part 4).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.StrongSelectionInvasionWanted

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal

/-! ### The epidemic and its equilibria -/

/-- The basic reproduction number `R₀ = β / (δ + α + γ)` of a strain transmitted at rate `β`,
of virulence `α` and cleared at rate `γ`, in a host population of natural death rate `δ`
(Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795, defined after its supplementary
Proposition 3). -/
noncomputable def reproductionNumber (δ β α γ : ℝ) : ℝ := β / (δ + α + γ)

/-- The susceptible density `S^⋆` at the equilibrium where the strain of transmission rate `β`,
virulence `α` and clearance rate `γ` alone is endemic:
`λ (1 - α (R₀ - 1) / (β - α)) / (δ R₀)` (Parsons, Lambert, Day and Gandon 2018;
arXiv:1711.09795, the single-strain equilibrium displayed before its supplementary Definition 1,
whose `α₁` and `β₁` are this strain's `α` and `β`). -/
noncomputable def endemicSusceptible (lam δ β α γ : ℝ) : ℝ :=
  lam / (δ * reproductionNumber δ β α γ) *
    (1 - α * (reproductionNumber δ β α γ - 1) / (β - α))

/-- The infected density `I^⋆ = λ (R₀ - 1) / (β - α)` at the equilibrium where the strain of
transmission rate `β`, virulence `α` and clearance rate `γ` alone is endemic
(Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795, the single-strain equilibrium
displayed before its supplementary Definition 1). -/
noncomputable def endemicInfected (lam δ β α γ : ℝ) : ℝ :=
  lam * (reproductionNumber δ β α γ - 1) / (β - α)

/-- The total population density `N^⋆ = R₀ S^⋆` at the equilibrium where the strain of
transmission rate `β`, virulence `α` and clearance rate `γ` alone is endemic
(Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795, the single-strain equilibrium
displayed before its supplementary Definition 1). -/
noncomputable def endemicTotal (lam δ β α γ : ℝ) : ℝ :=
  reproductionNumber δ β α γ * endemicSusceptible lam δ β α γ

/-- The transition channels of the stochastic epidemic with `d` strains, one per line of the
source's table of transition rates (Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795,
the model section of its supplementary material). -/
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
process indexed by `ℝ≥0`, as in `MathlibExt.Biology.Epidemiology.StochasticSIR`. It is meant for
nonnegative rates and `t ≥ 0`; for `t < 0` the integral is `-∫ₜ⁰`, a non-integrable integrand
gives the integral `0`, and a negative integral gives `0`. -/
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
random time-change representation (Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795, its
supplementary section on the stochastic differential equation formulation; Ethier and Kurtz
1986, ch. 6, §4). Given counting paths
`y : Channel d → ℝ≥0 → ℕ` — in the intended use the paths of independent unit-rate Poisson
processes, one per channel; nothing else is required of them — the counts `S`, `I i` and `N` of
susceptible hosts, of hosts infected with strain `i`, and of the whole population satisfy, for
`t ≥ 0` and in `ℝ`,

* `S t = S 0 + y immigration (λ n t) - y susceptibleDeath (∫₀ᵗ δ S) -
  ∑ i, y (transmission i) (∫₀ᵗ β i S I i / N)`,
* `I i t = I i 0 + y (transmission i) (∫₀ᵗ β i S I i / N) -
  y (infectedDeath i) (∫₀ᵗ (δ + α i) I i) - y (clearance i) (∫₀ᵗ γ i I i)`,
* `N t = N 0 + y immigration (λ n t) - y susceptibleDeath (∫₀ᵗ δ S) -
  ∑ i, y (infectedDeath i) (∫₀ᵗ (δ + α i) I i) - y recoveredDeath (∫₀ᵗ δ R)`,

the clocks being those of `channelClock` and `R = N - S - ∑ i, I i` the recovered count. The
counts are natural numbers, so they are nonnegative by construction, and the paths are required
to be measurable (a càdlàg path is), so that the clocks are genuine Lebesgue integrals. -/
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
system size `n` and the equilibrium where strain `j` alone is endemic. -/
noncomputable def equilibriumDist {d : ℕ} (n : ℕ) (lam δ : ℝ) (β α γ : Fin d → ℝ) (j : Fin d)
    (S : ℝ → ℕ) (I : Fin d → ℝ → ℕ) (N : ℝ → ℕ) (t : ℝ) : ℝ :=
  |(S t : ℝ) / n - endemicSusceptible lam δ (β j) (α j) (γ j)|
    + ∑ i, |(I i t : ℝ) / n - if i = j then endemicInfected lam δ (β j) (α j) (γ j) else 0|
    + |(N t : ℝ) / n - endemicTotal lam δ (β j) (α j) (γ j)|

/-! ### The resident trajectory and Kendall's extinction probability -/

/-- **The deterministic trajectory of the resident strain**, the large-population limit of the
epidemic in which only the strain of transmission rate `β₁`, virulence `α₁` and clearance rate
`γ₁` is present: `Ṡ = λ - (β₁ I₁ / N + δ) S`, `İ₁ = (β₁ S / N - (δ + α₁ + γ₁)) I₁` and
`Ṅ = λ - δ N - α₁ I₁` on `[0, ∞)` (Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795, the
limit system of its supplementary Proposition 3 with the invading strain absent, the reduced
system displayed before its supplementary Theorem 1). -/
structure IsResidentSolution (lam δ β₁ α₁ γ₁ : ℝ) (S I₁ N : ℝ → ℝ) : Prop where
  /-- Susceptibles arrive at rate `λ` and leave by infection and death. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t → HasDerivAt S (lam - (β₁ * I₁ t / N t + δ) * S t) t
  /-- Infected hosts grow at the rate of transmission less that of removal. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I₁ ((β₁ * S t / N t - (δ + α₁ + γ₁)) * I₁ t) t
  /-- The population grows by immigration and shrinks by natural death and virulence. -/
  hasDerivAt_total : ∀ t, 0 ≤ t → HasDerivAt N (lam - δ * N t - α₁ * I₁ t) t

/-- **Kendall's integral** `J = ∫₀^∞ exp (-∫₀ˢ (β₂ S / N - ρ₂)) ρ₂ ds` for a mutant strain
transmitted at rate `β₂` and removed at rate `ρ₂ = δ + α₂ + γ₂` in the environment set by a
resident trajectory `(S, N)` (Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795, its
supplementary Theorem 1 and Corollary 1, after Kendall 1948). -/
noncomputable def kendallIntegral (β₂ ρ₂ : ℝ) (S N : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-∫ u in (0 : ℝ)..s, (β₂ * S u / N u - ρ₂)) * ρ₂

/-- **Kendall's extinction probability** `q = J / (1 + J)` of a time-inhomogeneous linear
birth-and-death process, here that of a single mutant host transmitted at rate `β₂` and removed
at rate `ρ₂ = δ + α₂ + γ₂` in the environment set by a resident trajectory `(S, N)`
(Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795, its supplementary Theorem 1 and
Corollary 1, after Kendall 1948). -/
noncomputable def kendallExtinction (β₂ ρ₂ : ℝ) (S N : ℝ → ℝ) : ℝ :=
  kendallIntegral β₂ ρ₂ S N / (1 + kendallIntegral β₂ ρ₂ S N)

/-- The selection gap `Λ = β₂ (1 / R₀,₁ - 1 / R₀,₂)` between a resident of basic reproduction
number `R₀,₁` and a mutant transmitted at rate `β₂` with basic reproduction number `R₀,₂`
(Parsons, Lambert, Day and Gandon 2018; arXiv:1711.09795, its supplementary Proposition 6). -/
noncomputable def selectionGap (β₂ R₀₁ R₀₂ : ℝ) : ℝ := β₂ * (1 / R₀₁ - 1 / R₀₂)

/-- The constant `K = (β₁ - α₁) β₂² δ / D` with
`D = ((Λ + δ) R₀,₁ α₁ - (δ R₀,₁ - Λ) β₁) Λ R₀,₁ - β₁ δ (β₁ - α₁) (R₀,₁ - 1)`
of the near-equilibrium expansion of the invasion probability (Parsons, Lambert, Day and
Gandon 2018; arXiv:1711.09795, its supplementary Proposition 6). -/
noncomputable def expansionConstant (δ β₁ β₂ α₁ R₀₁ gap : ℝ) : ℝ :=
  (β₁ - α₁) * β₂ ^ 2 * δ /
    (((gap + δ) * R₀₁ * α₁ - (δ * R₀₁ - gap) * β₁) * gap * R₀₁
      - β₁ * δ * (β₁ - α₁) * (R₀₁ - 1))

/-! ### The theorem -/

/-- **Strong-selection invasion probability of a mutant pathogen strain** (Parsons, Lambert, Day
and Gandon 2018, strong-selection results). In the stochastic epidemic of system size `n` with
two strains — the resident strain `0` and the mutant strain `1` — driven by independent
unit-rate Poisson processes, one per transition channel, with deterministic initial counts whose
densities converge to `(S(0), I(0), N(0))`, assume strong selection: `R₀ 0 < R₀ 1`, `1 < R₀ 0`
and `α 0 < δ`. Then, as `n → ∞`:

1. if the mutant starts at a macroscopic density, `I 1 (0) > 0`, the resident goes extinct with
   probability tending to `1`;
2. if the initial densities are those of the resident endemic equilibrium and the mutant starts
   in `k ≥ 1` copies, then for every `ε > 0` the probability that at some finite time the
   resident is extinct and the scaled state is within `ε` of the mutant endemic equilibrium
   tends to `1 - (R₀ 0 / R₀ 1) ^ k`;
3. if the resident starts at a macroscopic density `I 0 (0) > 0`, not necessarily the
   equilibrium one, and the mutant in `k ≥ 1` copies, the probability that the mutant goes
   extinct tends to `q ^ k`, where `q = J / (1 + J)` is Kendall's extinction probability of the
   mutant in the environment set by the resident trajectory with those initial densities — so
   the mutant fixes with probability tending to `1 - q ^ k`;
4. for initial densities `S^⋆ + ε s₀`, `I₁^⋆ + ε i₀`, `N^⋆ + ε n₀` deviating from the resident
   equilibrium, the invasion probability `1 - q` of a single mutant of part 3 satisfies
   `1 - q = 1 - R₀ 0 / R₀ 1 - ε (1 - R₀ 0 / R₀ 1)² K (R₀ 0 Λ s₀ - Λ n₀ - (β 0 - α 0) i₀) +
   O(ε²)` as `ε → 0⁺`, with `Λ = β 1 (1 / R₀ 0 - 1 / R₀ 1)` and `K` the constant
   `expansionConstant`.

The extinction of a strain is the event that its count vanishes at some time, and the fixation
of the mutant the complement of its extinction; these events are not assumed measurable, so
their probabilities are outer measures. The source states parts 1 and 2 for a mutant arriving at
the resident equilibrium (its Proposition 5), part 3 away from it (its Theorem 1 and
Corollary 1) and part 4 near it (its Proposition 6); its Proposition 3 (the law of large numbers
of Kurtz 1978) and Proposition 4 (the global asymptotic stability of the resident equilibrium
under strong selection) are the setting and are not stated here.

Source: T. L. Parsons, A. Lambert, T. Day and S. Gandon, "Pathogen evolution: slow and steady
spreads the best", Journal of The Royal Society Interface 15 (2018), 20180135,
https://doi.org/10.1098/rsif.2018.0135 (numbering as in the supplementary material of
arXiv:1711.09795: Definition 1, Proposition 5, Theorem 1, Corollary 1 and Proposition 6). -/
theorem_wanted strong_selection_invasion
    (lam δ : ℝ) (β α γ : Fin 2 → ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (hβ : ∀ i, 0 < β i)
    (hα : ∀ i, 0 ≤ α i) (hγ : ∀ i, 0 ≤ γ i)
    (R₁ R₂ : ℝ) (hR₁ : R₁ = reproductionNumber δ (β 0) (α 0) (γ 0))
    (hR₂ : R₂ = reproductionNumber δ (β 1) (α 1) (γ 1))
    (hstrong : R₁ < R₂) (hresident : 1 < R₁) (hvirulence : α 0 < δ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S Npop : ℕ → ℝ → Ω → ℕ) (I : ℕ → Fin 2 → ℝ → Ω → ℕ) (y : ℕ → Channel 2 → ℝ≥0 → Ω → ℕ)
    (hy : ∀ n c, IsPoissonProcess (y n c) 1 P)
    (hindep : ∀ n, iIndepFun (fun (c : Channel 2) (ω : Ω) (t : ℝ≥0) => y n c t ω) P)
    (hpath : ∀ n, ∀ᵐ ω ∂P, IsEpidemicPath n lam δ β α γ (fun c t => y n c t ω)
      (fun t => S n t ω) (fun i t => I n i t ω) (fun t => Npop n t ω))
    (S₀ N₀ : ℕ → ℕ) (I₀ : ℕ → Fin 2 → ℕ)
    (hS₀ : ∀ n, ∀ᵐ ω ∂P, S n 0 ω = S₀ n) (hI₀ : ∀ n i, ∀ᵐ ω ∂P, I n i 0 ω = I₀ n i)
    (hN₀ : ∀ n, ∀ᵐ ω ∂P, Npop n 0 ω = N₀ n)
    (Sinit Ninit : ℝ) (Iinit : Fin 2 → ℝ)
    (hSinit : Tendsto (fun n : ℕ => (S₀ n : ℝ) / n) atTop (𝓝 Sinit))
    (hIinit : ∀ i, Tendsto (fun n : ℕ => (I₀ n i : ℝ) / n) atTop (𝓝 (Iinit i)))
    (hNinit : Tendsto (fun n : ℕ => (N₀ n : ℝ) / n) atTop (𝓝 Ninit)) :
    (0 < Iinit 1 →
      Tendsto (fun n => P.real {ω | ∃ t, 0 ≤ t ∧ I n 0 t ω = 0}) atTop (𝓝 1))
    ∧ (Sinit = endemicSusceptible lam δ (β 0) (α 0) (γ 0) →
      Iinit 0 = endemicInfected lam δ (β 0) (α 0) (γ 0) →
      Ninit = endemicTotal lam δ (β 0) (α 0) (γ 0) →
      ∀ k : ℕ, 0 < k → (∀ n, I₀ n 1 = k) → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => P.real {ω | ∃ t, 0 ≤ t ∧ I n 0 t ω = 0 ∧
            equilibriumDist n lam δ β α γ 1 (fun u => S n u ω) (fun i u => I n i u ω)
              (fun u => Npop n u ω) t < ε}) atTop (𝓝 (1 - (R₁ / R₂) ^ k)))
    ∧ (0 < Iinit 0 → ∀ k : ℕ, 0 < k → (∀ n, I₀ n 1 = k) →
      ∀ Sdet I₁det Ndet : ℝ → ℝ,
        IsResidentSolution lam δ (β 0) (α 0) (γ 0) Sdet I₁det Ndet →
        Sdet 0 = Sinit → I₁det 0 = Iinit 0 → Ndet 0 = Ninit →
        Tendsto (fun n => P.real {ω | ∃ t, 0 ≤ t ∧ I n 1 t ω = 0}) atTop
          (𝓝 (kendallExtinction (β 1) (δ + α 1 + γ 1) Sdet Ndet ^ k)))
    ∧ (∀ s₀ i₀ n₀ : ℝ, ∀ q : ℝ → ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ Sdet I₁det Ndet : ℝ → ℝ,
        IsResidentSolution lam δ (β 0) (α 0) (γ 0) Sdet I₁det Ndet ∧
          Sdet 0 = endemicSusceptible lam δ (β 0) (α 0) (γ 0) + ε * s₀ ∧
          I₁det 0 = endemicInfected lam δ (β 0) (α 0) (γ 0) + ε * i₀ ∧
          Ndet 0 = endemicTotal lam δ (β 0) (α 0) (γ 0) + ε * n₀ ∧
          q ε = kendallExtinction (β 1) (δ + α 1 + γ 1) Sdet Ndet) →
      (fun ε => (1 - q ε) - ((1 - R₁ / R₂) - ε * (1 - R₁ / R₂) ^ 2 *
          expansionConstant δ (β 0) (β 1) (α 0) R₁ (selectionGap (β 1) R₁ R₂) *
          (R₁ * selectionGap (β 1) R₁ R₂ * s₀ - selectionGap (β 1) R₁ R₂ * n₀
            - (β 0 - α 0) * i₀)))
        =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2)

end WantedExt.Biology.Epidemiology.StrongSelectionInvasionWanted
