/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Paninski: consistency of the spike-triggered average for elliptical stimuli

In a linear–nonlinear (LN) model a neuron responds to a stimulus `x ∈ ℝⁿ` with mean spike count
`g(k · x)` for a filter `k` and a nonnegative nonlinearity `g`. The spike-triggered average of
`N` stimulus–response pairs is `STA_N = (∑ y_i)⁻¹ ∑ y_i x_i`. Paninski (2003) showed that when the
stimulus distribution is elliptically symmetric with covariance `Σ`, `kᵀ Σ k > 0`, and the gain
`E[g(k · x) (k · x)]` is nonzero, the rescaled estimator `Σ⁻¹ STA_N` is consistent for the filter
direction: `STA_N` converges almost surely to `κ Σ k` with nonzero scalar
`κ = E[g(k · x) (k · x)] / (E[g(k · x)] · kᵀ Σ k)`. This consistency statement,
`tendsto_spikeTriggeredAverage`, is proved in
`Domains.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage`, where
`spikeTriggeredAverage`, `covMatrix`, `IsSpherical` and `IsElliptical` are defined. Conversely
(Theorem 1, necessity; Appendix A.1, Eq. (9)), for every centered stimulus law on `ℝⁿ`, `n ≥ 2`,
with finite second moments and positive definite covariance that is not elliptically symmetric,
some filter and nonnegative nonlinearity make the population spike-triggered average point away
from `Σ k`.

A law on `ℝⁿ` is elliptically symmetric when it is the image of a law invariant under every
orthogonal matrix by an invertible linear map. Stimulus–response pairs are identically
distributed and pairwise independent (Etemadi's form of the strong law, as in
`ProbabilityTheory.strong_law_ae`). The asymptotic normality and explicit rates are not
recorded here, because the statement used for this module does not fix them.

Sources: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.StrongLaw
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Domains.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage

@[expose] public section

namespace WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset Function

variable {n : ℕ}

/-- **Elliptical symmetry is necessary for consistency** (Paninski 2003, Theorem 1, necessity;
Appendix A.1, Eq. (9)). Let `n ≥ 2` and let `ν` be a probability law on `ℝⁿ` that is centered
(`x_i` integrable with `∫ x_i dν = 0` for each `i`), has finite second moments (`x_i x_j`
integrable for all `i, j`), has positive definite second-moment matrix `Σ = covMatrix ν`, and is
not elliptically symmetric. Then there are a filter `k` with `kᵀ Σ k > 0` and a measurable
nonlinearity `g ≥ 0` with `g(k · x)` and `g(k · x) x` integrable and `∫ g(k · x) dν > 0`, such
that the population spike-triggered average `(∫ g(k · x) dν)⁻¹ ∫ g(k · x) x dν` (the almost sure
limit of `STA_N` under the strong law) is not equal to `c Σ k` for any real `c`.

This is the source's statement after whitening by `Σ^{-1/2}`, which turns "not radially
symmetric" into "not elliptically symmetric" and the direction `v` into `Σ k`. Both
restrictions are needed: for `n = 1` every vector is a multiple of `Σ k ≠ 0`, and a centered law
supported on a line in `ℝ²` is not elliptical but has its population average along `Σ k` for
every such `k` and `g`; positive definiteness of `Σ` excludes such laws.

Source: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1, Eq. (9). -/
public theorem_wanted exists_spikeTriggeredAverage_not_parallel (hn : 2 ≤ n)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (hcent : ∀ i, Integrable (fun x => x i) ν ∧ ∫ x, x i ∂ν = 0)
    (hsq : ∀ i j, Integrable (fun x => x i * x j) ν) (hpd : (covMatrix ν).PosDef)
    (hell : ¬ IsElliptical ν) :
    ∃ k : Fin n → ℝ, 0 < k ⬝ᵥ covMatrix ν *ᵥ k ∧ ∃ g : ℝ → ℝ, Measurable g ∧ (∀ s, 0 ≤ g s) ∧
      Integrable (fun x => g (k ⬝ᵥ x)) ν ∧ Integrable (fun x => g (k ⬝ᵥ x) • x) ν ∧
      0 < ∫ x, g (k ⬝ᵥ x) ∂ν ∧
      ∀ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂ν)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂ν ≠ c • (covMatrix ν *ᵥ k)

end WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted
