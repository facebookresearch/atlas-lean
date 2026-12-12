/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.SampleLaw
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform

/-! # Insert-length sampling and covering probabilities for indel detection -/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.IndelSamplingCoverageWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- The Gaussian error function expressed through the standard-normal CDF:
`erf x = 2 Φ(√2 x) - 1`. -/
noncomputable def gaussianErf (x : ℝ) : ℝ :=
  2 * cdf (gaussianReal 0 1) (Real.sqrt 2 * x) - 1

/-- The arithmetic mean of `k` real observations. It is used only with `0 < k`. -/
noncomputable def sampleMean {Ω : Type*} {k : ℕ} (X : Fin k → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, X i ω) / k

/-- Real conditional probability `P(A ∣ B) = P(A ∩ B) / P(B)`. Real division makes this `0`
when `P(B) = 0`; the mixture theorem below therefore also covers zero-mass count events. -/
noncomputable def conditionalProbabilityReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Set Ω) : ℝ :=
  P.real (A ∩ B) / P.real B

/-- **Sampling, covering and false-positive probabilities for insert-length indel detection.**
Let insert lengths be i.i.d. `N(λ, σ²)`, with `σ > 0`, let the tested size satisfy `δ ≥ 0`,
and let `k > 0` inserts span a candidate site. Their mean is in the two-sided interval
`[λ - δ, λ + δ]` with probability `erf(δ√k/(σ√2))`; either one-sided interval has probability
`(1 + erf(δ√k/(σ√2)))/2`.

For the source's uniform-placement model, if `G > 0` positions are available on a homozygous
haploid source and exactly `l - m` starts cover the site, with `m ≤ l` and `l - m ≤ G`, the
coverage probability is `(l - m)/G`; for a heterozygous site there are `2G` positions and it is
`(l - m)/(2G)`. The two displayed finite uniform laws encode these counts after relabelling the
favorable starts. The minimum admissible length is `m = 2r` for a deletion and `m = 2r + δ` for
an insertion.

Finally, if `K` has a Poisson law (zero rate allowed) and `C k` is the confidence interval used
when `K = k`, total probability gives `P(M ∈ C(K))` as the sum of the conditional acceptance
probabilities times the Poisson masses. The complete event and every count-specific piece are
assumed measurable. The `k = 0` term uses the explicitly supplied set `C 0`; no mean of an empty
sample is asserted. The false-positive probability is the complement of this displayed acceptance
probability.

Source: M. C. Wendl and R. K. Wilson, "Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment", BMC Genomics 10 (2009), 359,
https://doi.org/10.1186/1471-2164-10-359, Theorem 1, Lemma 2, Theorems 3 and 4,
Corollaries 5 and 6, and equations (1)--(8). -/
public theorem_wanted indelSamplingAndCoveringProbabilities
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (mean σ δ : ℝ) (hσ : 0 < σ) (hδ : 0 ≤ δ) (k : ℕ) (hk : 0 < k)
    (X : Fin k → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal mean (σ ^ 2).toNNReal) P)
    (hind : iIndepFun X P)
    (G l m : ℕ) (hG : 0 < G) (hml : m ≤ l) (hlG : l - m ≤ G)
    (K : Ω → ℕ) (M : Ω → ℝ) (C : ℕ → Set ℝ) (μ : ℝ≥0)
    (hK : HasLaw K (poissonMeasure μ) P)
    (hpieces : ∀ j, MeasurableSet {ω | M ω ∈ C j ∧ K ω = j})
    (hevent : MeasurableSet {ω | M ω ∈ C (K ω)}) :
    let x := δ * Real.sqrt k / (σ * Real.sqrt 2)
    let Mbar := sampleMean X
    P.real {ω | Mbar ω ∈ Set.Icc (mean - δ) (mean + δ)} = gaussianErf x ∧
      P.real {ω | Mbar ω ∈ Set.Ici (mean - δ)} = (1 + gaussianErf x) / 2 ∧
      P.real {ω | Mbar ω ∈ Set.Iic (mean + δ)} = (1 + gaussianErf x) / 2 ∧
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin G))).real
          {i | (i : ℕ) < l - m} = ((l - m : ℕ) : ℝ) / G ∧
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (2 * G)))).real
          {i | (i : ℕ) < l - m} = ((l - m : ℕ) : ℝ) / (2 * G) ∧
      P.real {ω | M ω ∈ C (K ω)} =
          ∑' j, conditionalProbabilityReal P {ω | M ω ∈ C j} {ω | K ω = j} *
            (poissonMeasure μ).real {j} ∧
        1 - P.real {ω | M ω ∈ C (K ω)} =
          1 - ∑' j, conditionalProbabilityReal P {ω | M ω ∈ C j} {ω | K ω = j} *
            (poissonMeasure μ).real {j}

end WantedExt.Biology.ComputationalBiology.IndelSamplingCoverageWanted
