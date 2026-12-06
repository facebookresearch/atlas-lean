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

/-! # Poisson CUSUM with a likelihood-ratio reference value -/

@[expose] public section

namespace WantedExt.Biology.PoissonCusumWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The count CUSUM with reference value `k`: `C 0 = 0` and
`C (n + 1) = max 0 (C n + y n - k)`. Coordinate `y n` is the source observation `y_{n+1}`, so
the statistic at time `n` uses the first `n` observations. -/
noncomputable def countCusum (k : ℝ) : ℕ → (ℕ → ℕ) → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun y => max 0 (countCusum k n y + (y n : ℝ) - k)

/-- The EWMA statistic with forgetting factor `γ`: `z 0 = 0` and
`z (n + 1) = γ * y n + (1 - γ) * z n`. Coordinate `y n` is the source observation
`y_{n+1}`. -/
noncomputable def ewma (γ : ℝ) : ℕ → (ℕ → ℕ) → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun y => γ * (y n : ℝ) + (1 - γ) * ewma γ n y

/-- For Poisson counts with positive means `μ₀ < μ₁`, the single-observation log-likelihood
ratio is `y * log (μ₁ / μ₀) - (μ₁ - μ₀)`. The reference
`k = (μ₁ - μ₀) / (log μ₁ - log μ₀)` lies strictly between the means. Page's likelihood-ratio
CUSUM equals the count CUSUM multiplied by the positive factor `a = log (μ₁ / μ₀)`; its strict
alarm threshold is correspondingly `a * h`. Both alarms occur at the first positive time
with statistic strictly above the threshold, or at `⊤` if there is no such time.

The EWMA alternative with `0 < γ ≤ 1` has geometric past-observation weights and a strict
alarm threshold `h`. Both recurrences start at zero, and coordinate `y n` represents `y_{n+1}`.
The hypothesis `0 < μ₀`, implicit in the finite Poisson likelihood-ratio formula, is explicit
here; together with `μ₀ < μ₁` it excludes the zero-mean boundary. Mutual absolute continuity
of the Poisson laws is a conclusion, not an additional assumption on the means.

Source: C. I. Siettos and L. Russo, "Mathematical modeling of infectious disease dynamics",
Virulence 4 (2013), 295–306, https://doi.org/10.4161/viru.24041, section "Statistical-Based
Methods for Epidemic Surveillance", subsection "Statistical process control methods including
cumulative sum (CUSUM) charts and exponentially weighted moving average (EWMA)-based methods":
the CUSUM recursion and alarm, the likelihood-ratio reference value and its Poisson form, and
the EWMA recursion and alarm. -/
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
