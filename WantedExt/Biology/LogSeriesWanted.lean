/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fisher's log-series as the maximum relative entropy abundance distribution
-/

@[expose] public section

namespace WantedExt.Biology.LogSeriesWanted

/-- `p` is a species abundance distribution on the positive integers with mean abundance
`mean`, where `p k` is the probability of abundance `k + 1`: `0 ≤ p k` for every `k`,
`∑ p k = 1` and `∑ (k + 1) p k = mean`, both series converging. -/
def IsAbundanceDistribution (mean : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧ HasSum (fun k : ℕ => (k + 1 : ℝ) * p k) mean

/-- Fisher's log-series probability at abundance `k + 1`:
`φ * ω^(k + 1) / (k + 1)`, where `φ = -1 / log (1 - ω)`.
It is a probability distribution when `0 < ω < 1`; outside that interval this
definition is only a totalized real formula. -/
noncomputable def logSeriesProb (ω : ℝ) (k : ℕ) : ℝ :=
  (-1 / Real.log (1 - ω)) * ω ^ (k + 1) / (k + 1 : ℝ)

/-- The relative entropy, in nats, of `p` with respect to the Jeffreys reference weights
`Pπ(k + 1) = c / (k + 1)` (`c > 0`): `-∑' k, p k * log (p k / (c / (k + 1)))`, the source's
`ΔH` of Eq. (10) with `Pπ(n) = c / n`. It is minus a Kullback–Leibler divergence, so larger
means closer to the reference. The weights are improper: their total mass is infinite. A zero
probability contributes zero. The series converges absolutely for every abundance distribution
with finite mean (`logSeries_maximizes_relativeEntropy`); `∑'` gives `0` for a series that
does not converge absolutely. -/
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

The source writes Eq. (14) as `P(n) = φ e^(-ωn) / n`, with the multipliers of Eq. (13) in
`exp (∑ λⱼ hⱼ - 1)`: the `ω` here is its `e^(-ω)`, `λ₁` here is its `ω`, and the mean equation
rewrites its parameter equations after Eq. (14).

This is the countably infinite, weighted counterpart of
`Chemistry.FiniteEnsembles.shannonEntropy_le_shannonEntropy_boltzmannProb`.

Source: S. Pueyo, F. He and T. Zillio, "The maximum entropy formalism and the
idiosyncratic theory of biodiversity", Ecology Letters 10(11) (2007), 1017–1028,
Eqs. (7) and (10)–(14) and the parameter equations after Eq. (14),
https://doi.org/10.1111/j.1461-0248.2007.01096.x; the parametrization is due to
R. A. Fisher, A. S. Corbet and C. B. Williams, "The relation between the number of species and
the number of individuals in a random sample of an animal population", J. Anim. Ecol. 12
(1943), 42–58. -/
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
