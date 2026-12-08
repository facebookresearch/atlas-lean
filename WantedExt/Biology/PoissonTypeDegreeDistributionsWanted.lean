/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.PoissonTypeDegreeDistributionsWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability

/-- The degree-law PGF solves `ψ' = α ψ^κ` on `[0,1]`, using derivatives within that interval
at its endpoints. Positivity of `α` and nonnegativity of `κ` are imposed in the characterization. -/
def PoissonType (ν : Measure ℕ) (α κ : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (pgf id ν) (α * (pgf id ν u) ^ κ) (Set.Icc (0 : ℝ) 1) u

/-- The PGF `ψ = pgf id ν` and its derivative `ψ'` within `[0,1]` are differentiable on `[0,1]`,
and `ψ''(u) * ψ(u) / ψ'(u) ^ 2 = κ` for every `u ∈ [0,1]`, where `ψ'` and `ψ''` are derivatives
within `[0,1]` and the division is real division (so the quotient is `0` where `ψ'(u) = 0`).
Differentiability records the existence of the derivatives appearing in the ratio. -/
def HasConstantDegreeRatio (ν : Measure ℕ) (κ : ℝ) : Prop :=
  DifferentiableOn ℝ (pgf id ν) (Set.Icc (0 : ℝ) 1) ∧
    DifferentiableOn ℝ (derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) u *
          pgf id ν u / (derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1) u) ^ 2 = κ

/-- **Poisson-type degree distributions.** For a probability law `ν` on `ℕ`, write
`ψ(u) = pgf id ν u = ∑' k, u^k * ν.real {k}` on `[0,1]`; in particular, `ψ(1) = 1`.
For `α > 0` and `κ ≥ 0`, the equation `ψ' = α ψ^κ` holds exactly for the following laws:
binomial with positive integer `n = 1 / (1 - κ)` and `p = α (1 - κ) ≤ 1` when `κ < 1`;
Poisson of rate `α` when `κ = 1`; and negative binomial with real shape `r = 1 / (κ - 1)`
and `p = α (κ - 1) / (α (κ - 1) + 1)` when `κ > 1`.
Here `p` is the failure-probability convention, so the canonical shape/mean measure is
`negBinomialMeasure r (r * p / (1 - p))`. The endpoint `κ = 0` gives `Bin(1, α)` and
`ψ(u) = 1 - α + α u`.

When `ψ(0) > 0` and `ψ'(0) > 0`, existence of a positive `α` solving the same equation is
equivalent to `ψ'' ψ / (ψ')² = κ` throughout `[0,1]`. The constants are `(n - 1) / n`, `1`,
and `(r + 1) / r` for the three families. All endpoint derivatives are taken within `[0,1]`;
no convergence outside the PGF's interval is assumed.

Source: I. Z. Kiss, E. Kenah and G. A. Rempała, "Necessary and sufficient conditions for exact
closures of epidemic equations on configuration model networks", Journal of Mathematical Biology
(2023), Eqs. (17)–(23), Table 1 and Theorem 1, https://doi.org/10.1007/s00285-023-01967-9.
The source states Eq. (19) for `α > 0` and `κ > 0` only; the `κ = 0` case is the Bernoulli
endpoint of this characterization. -/
theorem_wanted poissonType_characterization (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (∀ (α κ : ℝ) (hα : 0 < α), 0 ≤ κ →
      (PoissonType ν α κ ↔
        (∃ (n : ℕ) (p : unitInterval),
          0 < n ∧ κ < 1 ∧ (n : ℝ) = 1 / (1 - κ) ∧
            (p : ℝ) = α * (1 - κ) ∧ κ = ((n : ℝ) - 1) / n ∧ ν = binomial n p) ∨
        (κ = 1 ∧ ν = poissonMeasure ⟨α, hα.le⟩) ∨
        (∃ r p : ℝ,
          1 < κ ∧ 0 < r ∧ 0 < p ∧ p < 1 ∧ r = 1 / (κ - 1) ∧
            p = α * (κ - 1) / (α * (κ - 1) + 1) ∧ κ = (r + 1) / r ∧
            ν = negBinomialMeasure r (r * p / (1 - p))))) ∧
    (∀ α : ℝ, 0 < α → PoissonType ν α 0 →
      ∃ p : unitInterval, (p : ℝ) = α ∧ ν = binomial 1 p ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, pgf id ν u = 1 - α + α * u) ∧
    (0 < pgf id ν 0 → 0 < derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1) 0 →
      ∀ κ : ℝ, 0 ≤ κ →
        ((∃ α : ℝ, 0 < α ∧ PoissonType ν α κ) ↔ HasConstantDegreeRatio ν κ))

end WantedExt.Biology.PoissonTypeDegreeDistributionsWanted
