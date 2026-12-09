/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! # Evolutionary rescue from de novo mutations -/

@[expose] public section

namespace WantedExt.Biology.DeNovoEvolutionaryRescueWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The successful-lineage intensity under deterministic wild-type decline:
`N(t) = Nbar * exp (-(mu0 - lambda0) * t)`, division-associated mutation probability `ν`,
and independent establishment probability `pEst` for each single-cell founder. -/
noncomputable def successfulLineageIntensity (Nbar lambda0 mu0 ν pEst t : ℝ) : ℝ :=
  ν * lambda0 * (Nbar * Real.exp (-(mu0 - lambda0) * t)) * pEst

/-- A nonhomogeneous Poisson counting process of successful mutant lineages. It starts
at zero, has nondecreasing paths almost surely and independent increments, and its
increment over `(s,t]` has Poisson mean equal to the integral of the model's intensity. -/
def IsRescueProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℝ≥0 → Ω → ℕ) (Nbar lambda0 mu0 ν pEst : ℝ) : Prop :=
  (∀ᵐ ω ∂P, C 0 ω = 0) ∧
  (∀ᵐ ω ∂P, Monotone fun t => C t ω) ∧
  HasIndepIncrements C P ∧
  ∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω => C t ω - C s ω)
      (poissonMeasure (Real.toNNReal
        (∫ x in Ioc (s : ℝ) (t : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst x))) P

/-- Probability of at least one successful lineage at some finite integer observation
time. For a nondecreasing counting path, this detects a lineage arising at any finite time. -/
noncomputable def rescueProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℝ≥0 → Ω → ℕ) : ℝ :=
  P.real {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω}

/-- **Evolutionary rescue from de novo mutations.** With nonnegative initial abundance
and division rate, death rate `mu0 > lambda0`, mutation probability `ν ∈ [0,1]` and single-cell
establishment probability `pEst ∈ [0,1]`, a Poisson process of successful lineages with
intensity `ν * lambda0 * Nbar * exp (-(mu0 - lambda0) * t) * pEst` rescues the population with
probability `1 - exp (-∫₀^∞ intensity)`, equal to
`1 - exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst))`.
These equalities are exact within the deterministic-decline, rare-mutant Poisson model;
its application to the biological population is the source's approximation.

For two plasmid copy numbers, use the first-order mutation model `ν = u * n`, common
wild-type abundance and rates, and a copy-dependent establishment probability. When
`u`, `lambda0` and `Nbar` are positive, rescue is more likely for `n₁` than for `n₂` exactly
when `n₁ * pEst(n₁) > n₂ * pEst(n₂)`. The effective mutation probabilities must lie in
`[0,1]`. Positivity of the common mutation/division/abundance factor is the nondegenerate
source regime needed for this strict comparison; the main formula permits zero factors.

Sources: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, "The Model", Equations 2–3,
https://doi.org/10.1534/genetics.119.303012.
H. A. Orr and R. L. Unckless, "Population extinction and the genetics of adaptation",
American Naturalist 172 (2008), 160–169, https://doi.org/10.1086/589460. -/
public theorem_wanted de_novo_evolutionary_rescue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : ℝ≥0 → Ω → ℕ)
    (Nbar lambda0 mu0 ν pEst : ℝ) (hNbar : 0 ≤ Nbar) (hlambda0 : 0 ≤ lambda0)
    (hdecline : lambda0 < mu0) (hν : ν ∈ Icc 0 1) (hpEst : pEst ∈ Icc 0 1)
    (hprocess : IsRescueProcess P C Nbar lambda0 mu0 ν pEst) :
    rescueProbability P C =
      1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
        successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)) ∧
    (∫ t in Ioi (0 : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst t) =
      ν * lambda0 * Nbar / (mu0 - lambda0) * pEst ∧
    rescueProbability P C =
      1 - Real.exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst)) ∧
    (∀ (u : ℝ) (p : ℕ → ℝ) (n₁ n₂ : ℕ) (C₁ C₂ : ℝ≥0 → Ω → ℕ),
      0 < u → 0 < lambda0 → 0 < Nbar →
      u * (n₁ : ℝ) ≤ 1 → u * (n₂ : ℝ) ≤ 1 →
      p n₁ ∈ Icc 0 1 → p n₂ ∈ Icc 0 1 →
      IsRescueProcess P C₁ Nbar lambda0 mu0 (u * (n₁ : ℝ)) (p n₁) →
      IsRescueProcess P C₂ Nbar lambda0 mu0 (u * (n₂ : ℝ)) (p n₂) →
      (rescueProbability P C₁ > rescueProbability P C₂ ↔
        (n₁ : ℝ) * p n₁ > (n₂ : ℝ) * p n₂))

end WantedExt.Biology.DeNovoEvolutionaryRescueWanted
