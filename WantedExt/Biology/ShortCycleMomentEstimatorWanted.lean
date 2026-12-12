/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace WantedExt.Biology.ShortCycleMomentEstimatorWanted

/-- **Exact surrogate system of the short-cycle moment estimator.** The observations are the number
`b` of broken regions and the counts `c₂`, `c₃` of alternating 2- and 3-cycles in the breakpoint
graph of two circular genomes. Here `b = ∑ ℓ ≥ 2, ℓ c_ℓ`; trivial 1-cycles, and hence the total
number of fragile regions, are unobserved. Breakpoints are chosen uniformly in a model with 2-breaks
and 3-breaks.

The source gives leading-order approximations `n - b ≈ n exp(-γ)`,
`c₂ ≈ k₂ exp(-2γ)` and `c₃ ≈ (k₃ + 2 k₂² / n) exp(-3γ)`, where
`γ = (2 k₂ + 3 k₃) / n`. The second contribution to `c₃` comes from successive 2-breaks sharing
one edge. These approximations neglect splitting of longer cycles, whose probability is of
order `b / n²` when `b = O(n)`. The exact equalities below describe the estimator's surrogate
moment model; they do not assert exact finite-population stochastic moments or an error bound.

For `b > 0` and a positive candidate `γ`, the real-valued estimates are `n = b / (1 - exp(-γ))`,
`k₂ = c₂ exp(2γ)`, `k₃ = (n γ - 2 k₂) / 3` and `p = k₃ / (k₂ + k₃)`. The eliminated scalar equation
`γ exp(-3γ) = (1 - exp(-γ)) / b · (2 c₂ exp(-γ) + 3 c₃ - 6 c₂² exp(γ) (1 - exp(-γ)) / b)` holds
exactly when all three surrogate moments hold, together with the defining relation for `γ`. Both
reconstruction denominators are positive. The reconstructed rate belongs to `[0, 1]` exactly when
the reconstructed 3-break count is nonnegative. A numerical procedure must select a positive root;
existence and uniqueness for arbitrary observations are not asserted.

The target rate is `k₃ / (k₂ + k₃)`, and `k₂ + k₃` estimates the actual rearrangement count.
The method uses only `b`, `c₂`, `c₃` and makes no parsimony assumption. Simulation accuracy and
the approximately 26 percent mammalian estimate reported by the source are empirical results.

Source: N. Alexeev, R. Aidagulov and M. A. Alekseyev, "A Computational Method for the Rate
Estimation of Evolutionary Transpositions" (2015), arXiv:1501.07546,
https://doi.org/10.48550/arXiv.1501.07546. -/
public theorem_wanted short_cycle_moment_estimator (b c₂ c₃ : ℕ) (hb : 0 < b)
    (γ : ℝ) (hγ : 0 < γ) :
    let n : ℝ := b / (1 - Real.exp (-γ))
    let k₂ : ℝ := c₂ * Real.exp (2 * γ)
    let k₃ : ℝ := (n * γ - 2 * k₂) / 3
    let p : ℝ := k₃ / (k₂ + k₃)
    0 < 1 - Real.exp (-γ) ∧ 0 < n ∧ 0 ≤ k₂ ∧ 0 < k₂ + k₃ ∧
      (γ * Real.exp (-3 * γ) =
          (1 - Real.exp (-γ)) / b *
            (2 * c₂ * Real.exp (-γ) + 3 * c₃ -
              6 * (c₂ : ℝ) ^ 2 * Real.exp γ * (1 - Real.exp (-γ)) / b) ↔
        n - b = n * Real.exp (-γ) ∧
          (c₂ : ℝ) = k₂ * Real.exp (-2 * γ) ∧
          (c₃ : ℝ) = (k₃ + 2 * k₂ ^ 2 / n) * Real.exp (-3 * γ) ∧
          γ = (2 * k₂ + 3 * k₃) / n) ∧
      (0 ≤ p ∧ p ≤ 1 ↔ 0 ≤ k₃)

end WantedExt.Biology.ShortCycleMomentEstimatorWanted
