/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The heritability-informed priors as laws

The distributional reading of the prior families of
`Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors`: the ridge, Bolt and BayesR
priors are the centred Gaussian, two-Gaussian mixture and four-component mixture with the
variances fixed there, and their second moments are the `mixtureSecondMoment` values the
`Domains` module computes.

The second-moment algebra itself is proved in the `Domains` module; what is left here is the
identification of the mixtures as probability measures and the agreement of their variances
with that algebra.

## References

* Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of complex
  traits from individual-level data or summary statistics", *Nature Communications* 12
  (2021), 4192, Methods ("New prediction tools"), equations (1) and (4),
  <https://doi.org/10.1038/s41467-021-24485-y>.
-/

open MeasureTheory ProbabilityTheory

open Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.HeritabilityInformedPriorsWanted

/-- **The ridge prior is the centred Gaussian of variance `v · e j`**, whose second moment is
`ridgeVariance v e j`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of
complex traits from individual-level data or summary statistics", *Nature Communications* 12
(2021), 4192, https://doi.org/10.1038/s41467-021-24485-y, Methods ("New prediction tools"),
equation (1). -/
theorem_wanted ridgePrior_variance {m : ℕ} {v : ℝ} (hv : 0 < v) (e : Fin m → ℝ)
    (he : ∀ j, 0 < e j) (j : Fin m) (σ2 : NNReal) (hσ2 : (σ2 : ℝ) = ridgeVariance v e j) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 σ2) = ridgeVariance v e j

/-- **The Bolt prior is the two-Gaussian mixture** with weights `boltWeights p` and variances
`boltVariances p f2 e j`, and its second moment is `e j`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of
complex traits from individual-level data or summary statistics", *Nature Communications* 12
(2021), 4192, https://doi.org/10.1038/s41467-021-24485-y, Methods ("New prediction tools"),
equation (1). -/
theorem_wanted boltPrior_variance {m : ℕ} {p f2 : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hf2 : f2 ∈ Set.Ioo (0 : ℝ) 1) (e : Fin m → ℝ) (he : ∀ j, 0 < e j) (j : Fin m) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∫ x : ℝ, x ^ 2 ∂μ) = mixtureSecondMoment (boltWeights p) (boltVariances p f2 e j)

/-- **The BayesR prior is the four-component mixture** with weights `π` — a point mass at `0`
and three centred Gaussians — and its second moment is `e j`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of
complex traits from individual-level data or summary statistics", *Nature Communications* 12
(2021), 4192, https://doi.org/10.1038/s41467-021-24485-y, Methods ("New prediction tools"),
equation (4). -/
theorem_wanted bayesRPrior_variance {m : ℕ} {π : Fin 4 → ℝ} (hπpos : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) (hπ : π 1 / 100 + π 2 / 10 + π 3 ≠ 0)
    (e : Fin m → ℝ) (he : ∀ j, 0 < e j) (j : Fin m) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∫ x : ℝ, x ^ 2 ∂μ) = mixtureSecondMoment (bayesRWeights π) (bayesRVariances π e j)

end WantedExt.Biology.StatisticalGenetics.HeritabilityInformedPriorsWanted
