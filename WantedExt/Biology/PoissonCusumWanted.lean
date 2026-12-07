/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.Statistics.SequentialAnalysis
public import MathlibExt.Probability.Statistics.CountCusum

/-! # Poisson CUSUM with a likelihood-ratio reference value -/

@[expose] public section

namespace WantedExt.Biology.PoissonCusumWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- For Poisson counts with positive means `μ₀ < μ₁`, write `a = log (μ₁ / μ₀)` and
`k = (μ₁ - μ₀) / (log μ₁ - log μ₀)`, and let `h > 0` and `0 < γ ≤ 1`. Then `0 < a`,
`μ₀ < k < μ₁`, and for every count `m` the log-ratio of the Poisson point masses at `m` is
`m * a - (μ₁ - μ₀)`. The Poisson laws are mutually absolutely continuous, `llr` of the `μ₁` law
against the `μ₀` law at `m` equals that log-ratio, Page's likelihood-ratio CUSUM `pageCusum` is
`a` times `countCusum k`, and its first time `n ≥ 1` strictly above `a * h` is the first time
`n ≥ 1` with `countCusum k` strictly above `h`. The count-CUSUM alarm time is the first `n ≥ 1`
with `countCusum k n y > h`, or `⊤` if there is none. The EWMA has the closed form
`ewma γ n y = ∑_{i < n} γ (1 - γ)^(n - 1 - i) y i`, and its alarm time is the first `n ≥ 1`
with `ewma γ n y > h`, or `⊤` if there is none.

Source: C. I. Siettos and L. Russo, "Mathematical modeling of infectious disease dynamics",
Virulence 4 (2013), 295–306, https://doi.org/10.4161/viru.24041, section "Statistical-Based
Methods for Epidemic Surveillance", subsection "Statistical process control methods including
cumulative sum (CUSUM) charts and exponentially weighted moving average (EWMA)-based methods":
the CUSUM recursion and alarm, the likelihood-ratio reference value and its Poisson form, and
the EWMA recursion and alarm. The source does not prove `μ₀ < k < μ₁`, the identity with Page's
CUSUM, the log-likelihood-ratio formula, mutual absolute continuity or the EWMA closed form. -/
public theorem_wanted poissonCusum_likelihoodRatio (μ₀ μ₁ : ℝ≥0)
    (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ < μ₁) (h γ : ℝ) (hh : 0 < h)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    let a := Real.log ((μ₁ : ℝ) / (μ₀ : ℝ))
    let k := ((μ₁ : ℝ) - (μ₀ : ℝ)) / (Real.log (μ₁ : ℝ) - Real.log (μ₀ : ℝ))
    0 < a ∧
    (μ₀ : ℝ) < k ∧ k < (μ₁ : ℝ) ∧
    (∀ m : ℕ,
      Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m}) =
        (m : ℝ) * a - ((μ₁ : ℝ) - (μ₀ : ℝ))) ∧
    (∃ (h₁₀ : poissonMeasure μ₁ ≪ poissonMeasure μ₀)
        (h₀₁ : poissonMeasure μ₀ ≪ poissonMeasure μ₁),
      (∀ m : ℕ, llr (poissonMeasure μ₁) (poissonMeasure μ₀) m =
        Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m})) ∧
      (∀ (y : ℕ → ℕ) (n : ℕ),
        pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁ n y =
          a * countCusum k n y) ∧
      (∀ y : ℕ → ℕ,
        hittingAfter (pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁)
            (Set.Ioi (a * h)) 1 y =
          hittingAfter (countCusum k) (Set.Ioi h) 1 y)) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      hittingAfter (countCusum k) (Set.Ioi h) 1 y = (n : WithTop ℕ) ↔
        1 ≤ n ∧ h < countCusum k n y ∧
          ∀ j : ℕ, 1 ≤ j → j < n → countCusum k j y ≤ h) ∧
    (∀ y : ℕ → ℕ,
      hittingAfter (countCusum k) (Set.Ioi h) 1 y = ⊤ ↔
        ∀ n : ℕ, 1 ≤ n → countCusum k n y ≤ h) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      ewma γ n y =
        ∑ i ∈ Finset.range n, γ * (1 - γ) ^ (n - 1 - i) * (y i : ℝ)) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      hittingAfter (ewma γ) (Set.Ioi h) 1 y = (n : WithTop ℕ) ↔
        1 ≤ n ∧ h < ewma γ n y ∧
          ∀ j : ℕ, 1 ≤ j → j < n → ewma γ j y ≤ h) ∧
    (∀ y : ℕ → ℕ,
      hittingAfter (ewma γ) (Set.Ioi h) 1 y = ⊤ ↔
        ∀ n : ℕ, 1 ≤ n → ewma γ n y ≤ h)

end WantedExt.Biology.PoissonCusumWanted
