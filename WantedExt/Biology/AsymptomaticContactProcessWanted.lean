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

/-!
# Extinction of the asymptomatic contact process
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
its Kolmogorov forward equations on all finite-site observables. Such observables and their
generators are bounded and measurable. Only nonnegative times are used. -/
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
limit, since infection by a symptomatic neighbour becomes instantaneous. -/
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

end WantedExt.Biology.AsymptomaticContactProcessWanted
