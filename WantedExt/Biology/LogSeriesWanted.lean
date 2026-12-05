/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles

/-!
# Fisher's log-series as the maximum relative entropy abundance distribution
-/

@[expose] public section

namespace WantedExt.Biology.LogSeriesWanted

/-- A species abundance distribution on positive integers, indexed by `k + 1`,
with mean abundance `mean`. `HasSum` requires convergence as well as the stated
normalization and mean. -/
def IsAbundanceDistribution (mean : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧ HasSum (fun k : ℕ => (k + 1 : ℝ) * p k) mean

/-- Fisher's log-series probability at abundance `k + 1`:
`φ * ω^(k + 1) / (k + 1)`, where `φ = -1 / log (1 - ω)`.
It is a probability distribution when `0 < ω < 1`; outside that interval this
definition is only a totalized real formula. -/
noncomputable def logSeriesProb (ω : ℝ) (k : ℕ) : ℝ :=
  (-1 / Real.log (1 - ω)) * ω ^ (k + 1) / (k + 1 : ℝ)

/-- Relative entropy in nats against the Jeffreys reference weights
`Pπ(k + 1) = c / (k + 1)`, with `c > 0`. These weights are improper:
they need not sum to one. A zero probability contributes zero.
The entropy interpretation requires summability of the displayed summands,
which the wanted result establishes under the abundance constraints. -/
noncomputable def jeffreysRelativeEntropy (c : ℝ) (p : ℕ → ℝ) : ℝ :=
  -∑' k : ℕ, p k * Real.log (p k / (c / (k + 1 : ℝ)))

/-- **Fisher's log-series maximum relative entropy distribution.** For every
fixed mean abundance `mean > 1`, there is a unique `ω ∈ (0, 1)` satisfying
`mean = -ω / ((1 - ω) * log (1 - ω))`, with `ω = exp (-λ₁)` for a positive
Lagrange multiplier `λ₁`. The distribution
`P(k + 1) = φ * ω^(k + 1) / (k + 1)`, `φ = -1 / log (1 - ω)`, is normalized
and has that mean. For every positive scale `c` of the improper Jeffreys
reference `c / (k + 1)`, it uniquely maximizes relative entropy among all
nonnegative normalized abundance distributions with this mean.
Finite mean also ensures absolute summability of the relative entropy series;
this is asserted as a conclusion rather than imposed on competitors.

This is the countably infinite, weighted counterpart of
`Chemistry.FiniteEnsembles.shannonEntropy_le_shannonEntropy_boltzmannProb`.

Source: S. Pueyo, F. He and T. Zillio, "The maximum entropy formalism and the
idiosyncratic theory of biodiversity", Ecology Letters 10(11) (2007), 1017–1028,
Eqs. (7)–(16) and Appendix B,
https://doi.org/10.1111/j.1461-0248.2007.01096.x. -/
theorem_wanted logSeries_maximizes_relativeEntropy (mean : ℝ) (hmean : 1 < mean) :
    ∃ ω lambda₁ : ℝ,
      0 < ω ∧ ω < 1 ∧ 0 < lambda₁ ∧ ω = Real.exp (-lambda₁) ∧
      mean = -ω / ((1 - ω) * Real.log (1 - ω)) ∧
      (∀ ω' : ℝ, 0 < ω' → ω' < 1 →
        mean = -ω' / ((1 - ω') * Real.log (1 - ω')) → ω' = ω) ∧
      IsAbundanceDistribution mean (logSeriesProb ω) ∧
      (∀ c : ℝ, 0 < c → ∀ p : ℕ → ℝ, IsAbundanceDistribution mean p →
        Summable (fun k => p k * Real.log (p k / (c / (k + 1 : ℝ)))) ∧
        jeffreysRelativeEntropy c p ≤ jeffreysRelativeEntropy c (logSeriesProb ω) ∧
        (jeffreysRelativeEntropy c p = jeffreysRelativeEntropy c (logSeriesProb ω) ↔
          p = logSeriesProb ω))

end WantedExt.Biology.LogSeriesWanted
