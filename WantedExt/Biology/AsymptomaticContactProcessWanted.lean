/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.EarlyEpidemicBranching
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Extinction and phase diagram of the asymptomatic contact process
-/

@[expose] public section

namespace WantedExt.Biology.AsymptomaticContactProcessWanted

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

/-- Configurations on `ℤ^d`, with states `0` healthy, `1` asymptomatic, and `2` symptomatic. -/
abbrev Configuration (d : ℕ) := (Fin d → ℤ) → Fin 3

/-- The fraction of the `2d` nearest neighbours in state `i`, for positive dimension. -/
noncomputable def neighbourFraction (d : ℕ) (i : Fin 3) (x : Fin d → ℤ)
    (ξ : Configuration d) : ℝ :=
  (∑ j : Fin d, ((if ξ (x + Pi.single j 1) = i then 1 else 0) +
    (if ξ (x - Pi.single j 1) = i then 1 else 0))) / (2 * (d : ℝ))

/-- The generator on an observable depending only on the finite set `S`.
Infections enter state `1`; progression has rate `γ`, and both infected states recover
at rate `1`. Infection rates use neighbour fractions rather than neighbour counts. -/
noncomputable def generator (d : ℕ) (lambda1 lambda2 γ : ℝ≥0) (S : Finset (Fin d → ℤ))
    (f : Configuration d → ℝ) (ξ : Configuration d) : ℝ := by
  classical
  exact ∑ x ∈ S,
    if ξ x = 0 then
      ((lambda1 : ℝ) * neighbourFraction d 1 x ξ +
        (lambda2 : ℝ) * neighbourFraction d 2 x ξ) * (f (Function.update ξ x 1) - f ξ)
    else if ξ x = 1 then
      (γ : ℝ) * (f (Function.update ξ x 2) - f ξ) +
        (f (Function.update ξ x 0) - f ξ)
    else f (Function.update ξ x 0) - f ξ

/-- One-time probability laws of the finite-rate process started at `ξ₀`, specified by
its Kolmogorov forward equations on all finite-site observables. Only nonnegative times are
used. -/
def IsFiniteRateProcess (d : ℕ) (lambda1 lambda2 γ : ℝ≥0) (ξ₀ : Configuration d)
    (μ : ℝ → ProbabilityMeasure (Configuration d)) : Prop :=
  μ 0 = diracProba ξ₀ ∧
  ∀ (S : Finset (Fin d → ℤ)) (f : Configuration d → ℝ),
    (∀ ξ η : Configuration d, (∀ x ∈ S, ξ x = η x) → f ξ = f η) →
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => ∫ ξ, f ξ ∂(μ s).toMeasure)
        (∫ ξ, generator d lambda1 lambda2 γ S f ξ ∂(μ t).toMeasure) (Set.Ici 0) t

/-- Finite symptomatic rates use the forward equations. The rate `lambda2 = ∞` means a weak
limit of the finite-rate laws as the symptomatic rate tends to infinity, at every positive
time, from the same initial configuration. No continuity at time zero is imposed on that
limit. -/
def IsAsymptomaticContactProcess (d : ℕ) (lambda1 : ℝ≥0) (lambda2 : ℝ≥0∞) (γ : ℝ≥0)
    (ξ₀ : Configuration d) (μ : ℝ → ProbabilityMeasure (Configuration d)) : Prop := by
  classical
  exact if lambda2 = ⊤ then
    μ 0 = diracProba ξ₀ ∧
    ∃ ν : ℝ≥0 → ℝ → ProbabilityMeasure (Configuration d),
      (∀ r, IsFiniteRateProcess d lambda1 r γ ξ₀ (ν r)) ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun r => ν r t) atTop (𝓝 (μ t))
  else IsFiniteRateProcess d lambda1 lambda2.toNNReal γ ξ₀ μ

/-- Infected-site density at `x`: the probability of being asymptomatic or symptomatic. -/
noncomputable def infectedDensity (d : ℕ) (μ : ProbabilityMeasure (Configuration d))
    (x : Fin d → ℤ) : ℝ :=
  μ.toMeasure.real {ξ | ξ x ≠ 0}

/-- **Extinction at small asymptomatic infection rate.** In positive dimension `d`, for
nonnegative `γ < 1 / (4d - 1)`, there is a positive asymptomatic-rate threshold depending
only on `d` and `γ`. Below it, the infected-site density tends to zero at every site from
every initial configuration, for every symptomatic rate, including its infinite-rate limit.
The nonnegative rate types and `hd` make the model's rate and dimension conditions explicit.

Source: Nicolas Lanchier, "On the extinction phase of the contact process with an
asymptomatic state", Electronic Communications in Probability 31 (2026), 1–11,
https://doi.org/10.1214/26-ecp779; arXiv:2510.21092, Theorem 1 and Section 1. -/
theorem_wanted exists_pos_forall_tendsto_infectedDensity (d : ℕ) (hd : 0 < d)
    (γ : ℝ≥0) (hγ : (γ : ℝ) < 1 / (4 * (d : ℝ) - 1)) :
    ∃ threshold : ℝ≥0, 0 < threshold ∧
      ∀ (lambda1 : ℝ≥0) (hsmall : lambda1 < threshold),
      ∀ (lambda2 : ℝ≥0∞) (ξ₀ : Configuration d)
        (μ : ℝ → ProbabilityMeasure (Configuration d))
        (hprocess : IsAsymptomaticContactProcess d lambda1 lambda2 γ ξ₀ μ),
        ∀ x : Fin d → ℤ, Tendsto (fun t => infectedDensity d (μ t) x) atTop (𝓝 0)

/-! ## Phase diagram across infection and progression rates -/

/-- The number of sites of the box `[-n, n]^d` of `ℤ^d`. -/
noncomputable def boxCard (d n : ℕ) : ℕ :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) n) : Finset (Fin d → ℤ)).card

/-- The number of infected sites (state `1` or `2`) of a configuration within the box
`[-n, n]^d`. -/
noncomputable def boxInfectedCount (d : ℕ) (ξ : Configuration d) (n : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) n)).filter
    (fun x => ξ x ≠ 0)).card

/-- The infected-site density of a configuration within the box `[-n, n]^d`. -/
noncomputable def boxDensity (d : ℕ) (ξ : Configuration d) (n : ℕ) : ℝ :=
  (boxInfectedCount d ξ n : ℝ) / (boxCard d n : ℝ)

/-- **Positive density of infected sites.** The box densities of a configuration stay bounded
away from `0` as the box grows: their `liminf` is positive. -/
def PositiveDensity (d : ℕ) (ξ₀ : Configuration d) : Prop :=
  0 < liminf (fun n => boxDensity d ξ₀ n) atTop

/-- **Local extinction from a fixed initial configuration.** Along every process of the given
rates started at `ξ₀`, the infected-site density at every site tends to `0`. -/
def DiesOutLocallyFrom (d : ℕ) (lambda1 lambda2 γ : ℝ≥0) (ξ₀ : Configuration d) : Prop :=
  ∀ μ : ℝ → ProbabilityMeasure (Configuration d),
    IsFiniteRateProcess d lambda1 lambda2 γ ξ₀ μ →
    ∀ x, Tendsto (fun t => infectedDensity d (μ t) x) atTop (𝓝 0)

/-- **Local survival from a fixed initial configuration.** Some process of the given rates
started at `ξ₀` has infected-site density at the origin bounded away from `0` for all large
times. -/
def SurvivesLocallyFrom (d : ℕ) (lambda1 lambda2 γ : ℝ≥0) (ξ₀ : Configuration d) : Prop :=
  ∃ μ : ℝ → ProbabilityMeasure (Configuration d),
    IsFiniteRateProcess d lambda1 lambda2 γ ξ₀ μ ∧
    0 < liminf (fun t => infectedDensity d (μ t) 0) atTop

/-- **Local extinction**, starting from every initial configuration of positive density. The
source's extinction arguments do not depend on the starting configuration, so this is stated for
every deterministic configuration of positive density rather than only for translation-invariant
initial laws. -/
def DiesOutLocally (d : ℕ) (lambda1 lambda2 γ : ℝ≥0) : Prop :=
  ∀ ξ₀, PositiveDensity d ξ₀ → DiesOutLocallyFrom d lambda1 lambda2 γ ξ₀

/-- The shift of a configuration by `v`: site `x` of the shifted configuration reads off site
`x - v` of `ξ`. -/
def shiftConfig (d : ℕ) (v : Fin d → ℤ) (ξ : Configuration d) : Configuration d :=
  fun x => ξ (x - v)

/-- **Translation invariance.** A probability law on configurations is translation-invariant
when every shift of `ℤ^d` leaves it unchanged. -/
def IsTranslationInvariant (d : ℕ) (ν : ProbabilityMeasure (Configuration d)) : Prop :=
  ∀ v : Fin d → ℤ, ν.toMeasure.map (shiftConfig d v) = ν.toMeasure

/-- **Infinitely many asymptomatic and symptomatic sites, almost surely.** -/
def HasInfinitelyManyEach (d : ℕ) (ν : ProbabilityMeasure (Configuration d)) : Prop :=
  ∀ᵐ ξ ∂ν.toMeasure, {x | ξ x = 1}.Infinite ∧ {x | ξ x = 2}.Infinite

/-- One-time probability laws of the finite-rate process started from the initial law `ν`,
specified by its Kolmogorov forward equations on all finite-site observables: as
`IsFiniteRateProcess`, but from a general initial distribution rather than a fixed starting
configuration (`IsFiniteRateProcess d lambda1 lambda2 γ ξ₀ μ` holds iff
`IsFiniteRateProcessFromLaw d lambda1 lambda2 γ (diracProba ξ₀) μ` does). -/
def IsFiniteRateProcessFromLaw (d : ℕ) (lambda1 lambda2 γ : ℝ≥0)
    (ν : ProbabilityMeasure (Configuration d)) (μ : ℝ → ProbabilityMeasure (Configuration d)) :
    Prop :=
  μ 0 = ν ∧
  ∀ (S : Finset (Fin d → ℤ)) (f : Configuration d → ℝ),
    (∀ ξ η : Configuration d, (∀ x ∈ S, ξ x = η x) → f ξ = f η) →
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => ∫ ξ, f ξ ∂(μ s).toMeasure)
        (∫ ξ, generator d lambda1 lambda2 γ S f ξ ∂(μ t).toMeasure) (Set.Ici 0) t

/-- **Local survival from a translation-invariant initial law.** Some process of the given rates
started from `ν` has infected-site density at the origin bounded away from `0` for all large
times. -/
def SurvivesLocallyFromLaw (d : ℕ) (lambda1 lambda2 γ : ℝ≥0)
    (ν : ProbabilityMeasure (Configuration d)) : Prop :=
  ∃ μ : ℝ → ProbabilityMeasure (Configuration d),
    IsFiniteRateProcessFromLaw d lambda1 lambda2 γ ν μ ∧
    0 < liminf (fun t => infectedDensity d (μ t) 0) atTop

/-- **Local survival**, starting from every translation-invariant initial law under which there
are almost surely infinitely many asymptomatic and symptomatic sites, matching the source's own
class of initial laws (§1). A positive density of infected sites alone, with no guarantee that
either state is present, does not force survival: at `lambda2 = 0`, the all-symptomatic
configuration has positive density but always dies out, since no site ever reaches state `1` and
only recoveries occur. -/
def SurvivesLocally (d : ℕ) (lambda1 lambda2 γ : ℝ≥0) : Prop :=
  ∀ ν : ProbabilityMeasure (Configuration d), IsTranslationInvariant d ν →
    HasInfinitelyManyEach d ν → SurvivesLocallyFromLaw d lambda1 lambda2 γ ν

/-- The configuration that is asymptomatic at every site. -/
noncomputable def allAsymptomatic (d : ℕ) : Configuration d := fun _ => 1

/-- The configuration with a single asymptomatic site at the origin and every other site
healthy. -/
noncomputable def singleSite (d : ℕ) : Configuration d :=
  Function.update (0 : Configuration d) 0 1

/-- **Global survival with positive probability.** Along some process of the given rates started
at `ξ₀`, the probability of not being everywhere healthy stays bounded away from `0` as
`t → ∞`. -/
def SurvivesGloballyWithPosProb (d : ℕ) (lambda1 lambda2 γ : ℝ≥0) (ξ₀ : Configuration d) : Prop :=
  ∃ μ : ℝ → ProbabilityMeasure (Configuration d),
    IsFiniteRateProcess d lambda1 lambda2 γ ξ₀ μ ∧
    0 < liminf (fun t => (μ t).toMeasure.real {ξ : Configuration d | ξ ≠ 0}) atTop

/-- **Critical infection rate of the basic contact process.** `βc` is the critical rate of the
basic (two-state) contact process on `ℤ^d`, realized here as the asymptomatic contact process
started from the all-asymptomatic configuration (no symptomatic sites present), with no
symptomatic progression (`γ = 0`) and no symptomatic infection (`lambda2 = 0`): state `2` is then
never reached from this start, so infection spreads only at rate `β`, the basic contact process's
own rate. At or below `βc` this process dies out locally; above it, it survives locally. -/
def IsCriticalRate (d : ℕ) (βc : ℝ≥0) : Prop :=
  0 < βc ∧
  (∀ β : ℝ≥0, β ≤ βc → DiesOutLocallyFrom d β 0 0 (allAsymptomatic d)) ∧
  (∀ β : ℝ≥0, βc < β → SurvivesLocallyFrom d β 0 0 (allAsymptomatic d))

/-- **Phase diagram of the contact process with an asymptomatic state, I.** Let `βc` be the
critical infection rate of the basic contact process on `ℤ^d`.
1. If `β1 < βc < β2`, the infection survives locally for every sufficiently large progression
   rate `γ`, and dies out locally for every sufficiently small `γ > 0`.
2. If `β2 < βc < β1`, the infection survives locally for every sufficiently small `γ > 0`, and
   dies out locally for every sufficiently large `γ`.

Survival (`SurvivesLocally`) is from every translation-invariant initial law with almost surely
infinitely many asymptomatic and symptomatic sites; extinction (`DiesOutLocally`) is from every
deterministic initial configuration with a positive density of infected sites.
`SurvivesLocally`/`DiesOutLocally` use an existential/universal process respectively because
uniqueness of solutions to the Kolmogorov forward equations defining the process is not assumed:
survival asks that some solution have the stated property, extinction asks it of every solution.

Source: Lamia Belhadji, Nicolas Lanchier and Max Mercer, "The contact process with an
asymptomatic state", Stochastic Processes and their Applications 176 (2024), 104417,
https://doi.org/10.1016/j.spa.2024.104417; arXiv:2308.00731, Theorems 1 and 3. -/
theorem_wanted phase_diagram_critical {d : ℕ} (hd : 0 < d) {βc : ℝ≥0}
    (hβc : IsCriticalRate d βc) :
    (∀ β1 β2 : ℝ≥0, β1 < βc → βc < β2 →
      (∀ᶠ γ in atTop, SurvivesLocally d β1 β2 γ) ∧
      (∀ᶠ γ in 𝓝[>] (0 : ℝ≥0), DiesOutLocally d β1 β2 γ)) ∧
    (∀ β1 β2 : ℝ≥0, β2 < βc → βc < β1 →
      (∀ᶠ γ in 𝓝[>] (0 : ℝ≥0), SurvivesLocally d β1 β2 γ) ∧
      (∀ᶠ γ in atTop, DiesOutLocally d β1 β2 γ))

/-- **Phase diagram of the contact process with an asymptomatic state, II.** Starting from
positive density, if `β1 = 0` and `γ < 1 / (4d - 1)`, the infection dies out locally for every
`β2 ≥ 0`, however large. Starting instead from a single asymptomatic site, if `d > 1` and
`β2 = 0`, the infection survives globally with positive probability for every sufficiently large
`β1`.

Source: Lamia Belhadji, Nicolas Lanchier and Max Mercer, "The contact process with an
asymptomatic state", Stochastic Processes and their Applications 176 (2024), 104417,
https://doi.org/10.1016/j.spa.2024.104417; arXiv:2308.00731, Theorems 2 and 4. -/
theorem_wanted phase_diagram_unconditional {d : ℕ} (hd : 0 < d) :
    (∀ γ : ℝ≥0, (γ : ℝ) < 1 / (4 * (d : ℝ) - 1) → ∀ β2 : ℝ≥0, DiesOutLocally d 0 β2 γ) ∧
    (1 < d → ∀ γ : ℝ≥0, ∀ᶠ β1 in atTop, SurvivesGloballyWithPosProb d β1 0 γ (singleSite d))

end WantedExt.Biology.AsymptomaticContactProcessWanted
