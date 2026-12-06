/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ConsecutiveSeeding

@[expose] public section

namespace WantedExt.Biology.ConsecutiveSeedingWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ConsecutiveSeeding
open scoped NNReal

/-- **Negative binomial clone sizes under consecutive seeding.** A finite primary tumour's
clones seed an initially empty metastatic site through independent Poisson streams of rates
`lam i > 0`; each arrival founds an independent lineage with common division and death rates
`b > d > 0`. The source's fixed-time model is `IsClonalSeeding`: measurable exponential
interarrival times and, conditional on arrivals, independent Kendall birth–death lineage sizes.
`hind` supplies independence of the complete input data across clones. Positive influx is
assumed for each listed clone so the real shape and the mean-based probability ratio are defined.

With `kᵢ = lam i / b`, `ρ = 1 - d / b`, `r = b - d`, and total influx `k = ∑ i, kᵢ`,
`meanSize (lam i) b d t = (kᵢ / ρ) * (exp (r * t) - 1)` is the expected clone size,
starts at zero, and solves `ȳᵢ' = r * ȳᵢ + lam i`. At every nonnegative time the clone sizes
are independent with mass `negBinomialPMF kᵢ (successProb b d t) m`, namely
`Γ(m + kᵢ) / (Γ(kᵢ) * m!) * q(t)^kᵢ * (1 - q(t))^m` for `m : ℕ`.
The shared success probability is `q(t) = ρ / (ρ + exp (r * t) - 1) = kᵢ / (ȳᵢ(t) + kᵢ)`.
The imported model specifies fixed-time laws; these conclusions require no additional
assumptions relating a lineage's sizes at different times.

Source: A. Heyde, J. G. Reiter, K. Naxerova and M. A. Nowak, "Consecutive seeding and transfer
of genetic diversity in metastasis", Proceedings of the National Academy of Sciences 116
(2019), 14129–14137, Model Formulation and Results, Eqs. [1] and [2], and SI Appendix,
https://doi.org/10.1073/pnas.1819408116. Background: D. G. Kendall, "On the generalized
birth-and-death process", Annals of Mathematical Statistics 19 (1948), 1–15. -/
theorem_wanted negBinomial_cloneSizes {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (lam : Fin N → ℝ≥0) (b d : ℝ)
    (T : Fin N → ℕ → Ω → ℝ) (X : Fin N → ℝ≥0 → ℕ → Ω → ℕ)
    (hd : 0 < d) (hdb : d < b) (hlam : ∀ i, 0 < lam i)
    (h : ∀ i, IsClonalSeeding P (lam i) b d (T i) (X i))
    (hind : iIndepFun (fun i ω ↦ ((fun n ↦ T i n ω), fun s j ↦ X i s j ω)) P) :
    (∀ i, meanSize (lam i) b d 0 = 0 ∧
      ∀ s, HasDerivAt (meanSize (lam i) b d) ((b - d) * meanSize (lam i) b d s + lam i) s) ∧
    ∀ t : ℝ≥0,
      (∀ i, Integrable (fun ω ↦ (cloneSize (T i) (X i) t ω : ℝ)) P ∧
        ∫ ω, (cloneSize (T i) (X i) t ω : ℝ) ∂P = meanSize (lam i) b d t) ∧
      (∀ i m, P.real {ω | cloneSize (T i) (X i) t ω = m} =
        negBinomialPMF (lam i / b) (successProb b d t) m) ∧
      (∀ i, successProb b d t = lam i / b / (meanSize (lam i) b d t + lam i / b)) ∧
      iIndepFun (fun i ↦ cloneSize (T i) (X i) t) P

end WantedExt.Biology.ConsecutiveSeedingWanted
