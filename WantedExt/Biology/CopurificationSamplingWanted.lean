/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.CopurificationSampling
public import MathlibExt.Probability.Distributions.PoissonGamma

@[expose] public section

namespace WantedExt.Biology.CopurificationSamplingWanted

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.Omics.CopurificationSampling
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped unitInterval Topology

/-- **Spectral-count sampling framework.** For a fixed finite prey–experiment count matrix
and `0 < p < 1`, retaining a cell means at least one of its independent spectra is genuine.
Its probability is `1 - (1 - p)^n`, zero at count zero, strictly increasing to one. The
realizations have independent Bernoulli cells and are independent across trials. For each
protein pair, average its binary-data score over the first `T > 0` realizations; these means
converge almost surely to the score's single-realization expectation, simultaneously for
all pairs. Finiteness makes every real-valued binary score measurable and integrable and
permits the simultaneous assertion.

The optional Hart statistic is the negative logarithm of the strict Poisson upper tail,
using the mean-first inclusive `poissonCDF`, when both interaction counts and their total
are positive. It is a Poisson approximation, not an exact hypergeometric-tail assertion.

Source: G. Tucker, P.-R. Loh and B. Berger, "A sampling framework for incorporating
quantitative mass spectrometry data in protein interaction analysis", BMC Bioinformatics
14 (2013), 299, sections "Sampling framework" and Discussion,
https://doi.org/10.1186/1471-2105-14-299. -/
public theorem_wanted sampling_framework {R E : Type*} [Fintype R] [Fintype E]
    (p : I) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (counts : R × E → ℕ) (score : R → R → BinaryMatrix R E → ℝ) :
    (∀ n : ℕ,
      (randomSubsetLaw (fun _ : Fin n => p)).real {b | ∃ i, b i = true} =
        (observationProb p n : ℝ) ∧
      (observationProb p n : ℝ) = 1 - (1 - (p : ℝ)) ^ n) ∧
    observationProb p 0 = 0 ∧
    StrictMono (observationProb p) ∧
    Tendsto (fun n => (observationProb p n : ℝ)) atTop (𝓝 1) ∧
    (∀ c : R × E, HasLaw (fun b : BinaryMatrix R E => b c)
      (bernoulliMeasure true false (observationProb p (counts c))) (matrixLaw p counts)) ∧
    iIndepFun (fun c (b : BinaryMatrix R E) => b c) (matrixLaw p counts) ∧
    (∀ t : ℕ, HasLaw (fun ω : ℕ → BinaryMatrix R E => ω t)
      (matrixLaw p counts) (trialLaw p counts)) ∧
    iIndepFun (fun t (ω : ℕ → BinaryMatrix R E) => ω t) (trialLaw p counts) ∧
    (∀ (A B : R) (ω : ℕ → BinaryMatrix R E) (T : ℕ), 0 < T →
      ensembleScore (score A B) ω T = (∑ t ∈ Finset.range T, score A B (ω t)) / T) ∧
    (∀ᵐ ω ∂trialLaw p counts, ∀ A B : R,
      Tendsto (ensembleScore (score A B) ω) atTop
        (𝓝 (∫ b, score A B b ∂matrixLaw p counts))) ∧
    (∀ x nA nB total : ℕ, 0 < nA → 0 < nB → 0 < total →
      Hart.poissonScore x nA nB total =
        some (-Real.log (1 - poissonCDF
          (((nA : ℝ) / total) * ((nB : ℝ) / total) * total) x)))

end WantedExt.Biology.CopurificationSamplingWanted
