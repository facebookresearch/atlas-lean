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
noncomputable def boxInfectedCount (d : ℕ) (ξ : Configuration d) (n : ℕ) : ℕ := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) n)).filter
    (fun x => ξ x ≠ 0)).card

/-- The infected-site density of a configuration within the box `[-n, n]^d`. -/
noncomputable def boxDensity (d : ℕ) (ξ : Configuration d) (n : ℕ) : ℝ :=
  (boxInfectedCount d ξ n : ℝ) / (boxCard d n : ℝ)

/-- **Positive density of infected sites.** The box densities of a configuration do not tend to
`0` as the box grows: their `liminf` is positive. -/
def PositiveDensity (d : ℕ) (ξ₀ : Configuration d) : Prop :=
  0 < liminf (fun n => boxDensity d ξ₀ n) atTop

/-- **Local extinction from a fixed initial configuration.** Along every process of the given
rates started at `ξ₀`, the infected-site density at every site tends to `0`. -/
def DiesOutLocallyFrom (d : ℕ) (lambda1 : ℝ≥0) (lambda2 : ℝ≥0∞) (γ : ℝ≥0)
    (ξ₀ : Configuration d) : Prop :=
  ∀ μ : ℝ → ProbabilityMeasure (Configuration d),
    IsAsymptomaticContactProcess d lambda1 lambda2 γ ξ₀ μ →
    ∀ x, Tendsto (fun t => infectedDensity d (μ t) x) atTop (𝓝 0)

/-- **Local survival from a fixed initial configuration.** Some process of the given rates
started at `ξ₀` has infected-site density at the origin not tending to `0`, that is, bounded
away from `0` along times tending to infinity. -/
def SurvivesLocallyFrom (d : ℕ) (lambda1 : ℝ≥0) (lambda2 : ℝ≥0∞) (γ : ℝ≥0)
    (ξ₀ : Configuration d) : Prop :=
  ∃ μ : ℝ → ProbabilityMeasure (Configuration d),
    IsAsymptomaticContactProcess d lambda1 lambda2 γ ξ₀ μ ∧
    0 < limsup (fun t => infectedDensity d (μ t) 0) atTop

/-- **Local extinction**, starting from every initial configuration of positive density. -/
def DiesOutLocally (d : ℕ) (lambda1 : ℝ≥0) (lambda2 : ℝ≥0∞) (γ : ℝ≥0) : Prop :=
  ∀ ξ₀, PositiveDensity d ξ₀ → DiesOutLocallyFrom d lambda1 lambda2 γ ξ₀

/-- **Local survival**, starting from every initial configuration of positive density. -/
def SurvivesLocally (d : ℕ) (lambda1 : ℝ≥0) (lambda2 : ℝ≥0∞) (γ : ℝ≥0) : Prop :=
  ∀ ξ₀, PositiveDensity d ξ₀ → SurvivesLocallyFrom d lambda1 lambda2 γ ξ₀

/-- The configuration with a single asymptomatic site at the origin and every other site
healthy. -/
noncomputable def singleSite (d : ℕ) : Configuration d :=
  Function.update (0 : Configuration d) 0 1

/-- **Global survival with positive probability.** Along some process of the given rates started
at `ξ₀`, the probability of not being everywhere healthy stays bounded away from `0` as
`t → ∞`. -/
def SurvivesGloballyWithPosProb (d : ℕ) (lambda1 : ℝ≥0) (lambda2 : ℝ≥0∞) (γ : ℝ≥0)
    (ξ₀ : Configuration d) : Prop :=
  ∃ μ : ℝ → ProbabilityMeasure (Configuration d),
    IsAsymptomaticContactProcess d lambda1 lambda2 γ ξ₀ μ ∧
    0 < liminf (fun t => (μ t).toMeasure.real {ξ : Configuration d | ξ ≠ 0}) atTop

/-- **Critical infection rate of the basic contact process.** `βc` is the critical rate of the
basic (two-state) contact process on `ℤ^d`, realized here as the asymptomatic contact process
with no symptomatic progression (`γ = 0`) and no symptomatic infection (`lambda2 = 0`): state `2`
is then never reached, and infection spreads only at rate `β`, the basic contact process's own
rate. At or below `βc` the process dies out locally from every initial configuration of positive
density; above it, it survives locally from every such configuration. -/
def IsCriticalRate (d : ℕ) (βc : ℝ≥0) : Prop :=
  0 < βc ∧
  (∀ β : ℝ≥0, β ≤ βc → DiesOutLocally d β 0 0) ∧
  (∀ β : ℝ≥0, βc < β → SurvivesLocally d β 0 0)

open Classical in
/-- **Phase diagram of the contact process with an asymptomatic state.** Let `βc` be the critical
infection rate of the basic contact process on `ℤ^d`. Starting from any configuration of positive
density of infected sites (states `1` and `2`):
1. If `β1 < βc < β2`, the infection survives locally for every sufficiently large progression
   rate `γ`, and dies out locally for every sufficiently small `γ > 0`.
2. If `β2 < βc < β1`, the infection survives locally for every sufficiently small `γ > 0`, and
   dies out locally for every sufficiently large `γ`.
3. If `β1 = 0` and `γ < 1 / (4d - 1)`, the infection dies out locally for every `β2 ≥ 0`, however
   large.
4. If `d > 1` and `β2 = 0`, then starting instead from a single asymptomatic site, the infection
   survives globally with positive probability for every sufficiently large `β1`.

Source: Lamia Belhadji, Nicolas Lanchier and Max Mercer, "The contact process with an
asymptomatic state", Stochastic Processes and their Applications 176 (2024), 104417,
https://doi.org/10.1016/j.spa.2024.104417; arXiv:2308.00731, Theorems 1-4. -/
theorem_wanted phase_diagram {d : ℕ} (hd : 0 < d) {βc : ℝ≥0} (hβc : IsCriticalRate d βc) :
    (∀ β1 β2 : ℝ≥0, β1 < βc → βc < β2 →
      (∀ᶠ γ in atTop, SurvivesLocally d β1 (β2 : ℝ≥0∞) γ) ∧
      (∀ᶠ γ in 𝓝[>] (0 : ℝ≥0), DiesOutLocally d β1 (β2 : ℝ≥0∞) γ)) ∧
    (∀ β1 β2 : ℝ≥0, β2 < βc → βc < β1 →
      (∀ᶠ γ in 𝓝[>] (0 : ℝ≥0), SurvivesLocally d β1 (β2 : ℝ≥0∞) γ) ∧
      (∀ᶠ γ in atTop, DiesOutLocally d β1 (β2 : ℝ≥0∞) γ)) ∧
    (∀ γ : ℝ≥0, (γ : ℝ) < 1 / (4 * (d : ℝ) - 1) →
      ∀ β2 : ℝ≥0, DiesOutLocally d 0 (β2 : ℝ≥0∞) γ) ∧
    (1 < d → ∀ γ : ℝ≥0, ∀ᶠ β1 in atTop,
      SurvivesGloballyWithPosProb d β1 (0 : ℝ≥0∞) γ (singleSite d))

end WantedExt.Biology.AsymptomaticContactProcessWanted
