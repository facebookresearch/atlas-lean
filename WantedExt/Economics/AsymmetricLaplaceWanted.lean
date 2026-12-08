/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Economics.AsymmetricLaplaceWanted

noncomputable def laplaceDensity (m α β x : ℝ) : ℝ :=
  α * β / (α + β) *
    if m ≤ x then Real.exp (-α * (x - m)) else Real.exp (-β * (m - x))

def asymmetricRates (α β : ℝ) : Prop := α ≠ β

noncomputable def alLaw (m a σ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (laplaceDensity m
    ((Real.sqrt (a ^ 2 + 2 * σ ^ 2) - a) / σ ^ 2)
    ((Real.sqrt (a ^ 2 + 2 * σ ^ 2) + a) / σ ^ 2) x)

def distributionData (m α β : ℝ) : Type :=
  { laws : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ //
    (laws.1 : Measure ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (laplaceDensity m α β x)) ∧
    (laws.1 : Measure ℝ) = alLaw m (1 / α - 1 / β) (Real.sqrt (2 / (α * β))) ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Ω → ℝ),
      (HasLaw Y (laws.2 : Measure ℝ) P ↔
        (∀ᵐ ω ∂P, 0 < Y ω) ∧
          HasLaw (fun ω ↦ Real.log (Y ω)) (laws.1 : Measure ℝ) P) ∧
      (HasLaw Y (laws.2 : Measure ℝ) P →
        (∀ y : ℝ, Real.exp m ≤ y →
          P.real {ω | y < Y ω} = β / (α + β) * (y / Real.exp m) ^ (-α)) ∧
        (∀ y : ℝ, 0 < y → y ≤ Real.exp m →
          P.real {ω | Y ω < y} = α / (α + β) * (y / Real.exp m) ^ β)) }

noncomputable def positiveGeometricMeasure (p : unitInterval) : Measure ℕ :=
  (geometricMeasure p).map Nat.succ

def geometricData (p : unitInterval) : Type :=
  { μ : ProbabilityMeasure ℕ //
    (μ : Measure ℕ) = positiveGeometricMeasure p ∧
    (μ : Measure ℕ).real {0} = 0 ∧
    (∀ n : ℕ, 1 ≤ n →
      (μ : Measure ℕ).real {n} = (1 - (p : ℝ)) ^ (n - 1) * (p : ℝ)) ∧
    Integrable (fun n : ℕ ↦ (n : ℝ)) (μ : Measure ℕ) ∧
    (∫ n : ℕ, (n : ℝ) ∂(μ : Measure ℕ)) = 1 / (p : ℝ) }

/-- **Asymmetric Laplace and double Pareto distributions.** Construct the Laplace and
 double Pareto probability laws for real `m` and positive rates `α`, `β`, with their
 defining density and positive-variable logarithmic characterization carried in
 `distributionData`. The Laplace law is asymmetric when `asymmetricRates α β` holds;
 equal rates are allowed. Its alternative notation is `AL(m, a, σ)`, represented by
 `alLaw`, where `a = 1 / α - 1 / β` and `σ = sqrt (2 / (α * β))`.

 The double Pareto junction parameter is `M = exp m` (the page's mode parameter).
 Its strict upper and lower tails have coefficients `β / (α + β)` and `α / (α + β)`;
 the lower-tail formula is for `0 < y ≤ M`. `HasLaw` includes almost-everywhere
 measurability. The auxiliary geometric data use support starting at one and mean
 `1 / p` for `0 < p < 1`, by shifting Mathlib's zero-based `geometricMeasure`.

 Source: A. A. Toda, "Incomplete market dynamics and cross-sectional distributions",
 Journal of Economic Theory 154:310–348 (2014),
 https://doi.org/10.1016/j.jet.2014.09.015. Section 5.1, equations (5.1), (5.2), and
 (5.4) in the author's version dated February 4, 2015. -/
def_wanted asymmetricLaplace_doublePareto_distributions
    (m α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    distributionData m α β ×
      ((p : unitInterval) → 0 < (p : ℝ) → (p : ℝ) < 1 → geometricData p)

end MathlibExt.Economics.AsymmetricLaplaceWanted
