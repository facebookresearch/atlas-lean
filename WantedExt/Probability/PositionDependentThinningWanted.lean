/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Poisson thinning with a position-dependent retention probability
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace MathlibExt.Probability.PoissonPointProcess

/-- For a finite intensity `μ₀` with total mass `m = μ₀(E)` and a retention function
`ρ : E → [0, 1]`, the measure on counting measures that is the sum over `n` of `exp(-m) / n!`
times `Measure.bind` of `μ₀ⁿ` with the following pointwise assignment of measures: given points
`x 1, …, x n`, draw independent Bernoulli marks with keep probabilities `ρ (x i)`, and return
the counting measure of the points whose mark is `true`, with multiplicity. For measurable `ρ`,
this is the law of the points of the mixed-binomial Poisson construction retained independently
given their locations, with keep probability `ρ(x)` (Last and Penrose, Definition 5.7). -/
noncomputable def thinnedPoissonPointProcess {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (ρ : E → unitInterval) : Measure (Measure E) :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (Real.exp (-μ₀.real univ) / n !) •
    (Measure.pi fun _ : Fin n => μ₀).bind fun x =>
      (Measure.pi fun i : Fin n => bernoulliMeasure true false (ρ (x i))).map fun b =>
        ((countingMeasure fun i => (x i, b i)).restrict {z | z.2 = true}).map Prod.fst

/-- **Position-dependent thinning.** For an arbitrary measurable space and finite intensity
`μ₀`, independently retaining each point with measurable probability `ρ` yields the Poisson
point process with intensity `μ(A) = ∫⁻ x in A, ρ(x) ∂μ₀`. The input law is the explicit
mixed-binomial construction with a conditional product of Bernoulli marks. The joint count
law on every finite family of pairwise disjoint measurable sets is the product of Poisson
laws with means `μ(A i)`. No positivity of the total intensity is required, and retention
probabilities zero and one are allowed.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process* (2017), authors' version
of 21 August 2017, Definition 3.1, Proposition 3.5, Definition 5.3, Proposition 5.5, Theorem 5.6,
Definition 5.7 and Corollary 5.9:
https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf. -/
theorem_wanted poissonPointProcess_thinning {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (ρ : E → unitInterval) (hρ : Measurable ρ) :
    let μ := μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))
    letI : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₀ (by
      have hle : μ ≤ μ₀.withDensity (1 : E → ℝ≥0∞) :=
        withDensity_mono (Filter.Eventually.of_forall fun x =>
          by simpa using ENNReal.ofReal_le_ofReal (ρ x).property.2)
      simpa only [withDensity_one] using hle)
    thinnedPoissonPointProcess μ₀ ρ = poissonPointProcess μ ∧
      ∀ (ι : Type*) [Fintype ι] (A : ι → Set E),
        (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
          (thinnedPoissonPointProcess μ₀ ρ).map (fun η i => η (A i)) =
            Measure.pi fun i =>
              (poissonMeasure (μ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)

end MathlibExt.Probability.PoissonPointProcess
