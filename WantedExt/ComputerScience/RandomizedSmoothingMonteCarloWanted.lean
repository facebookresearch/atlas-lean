/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Robustness.RandomizedSmoothing
public import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite-sample Monte Carlo certification for randomized smoothing
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.ExactTests

namespace Cslib.MachineLearning.Robustness

/-- **Finite-sample Monte Carlo certification for randomized smoothing.** For a measurable
classifier into a finite nonempty label set, `σ > 0`, `0 < α < 1`, and positive sample sizes
`n₀` and `n`, choose an empirical top class from the first Gaussian sample batch, breaking
ties by any selector `select`. Independently count this class in the second batch and let
`L = clopperPearsonLower n N_A (2 * α)`, the one-sided lower limit with error budget `α`
(the endpoint's parameter divides the error budget by two). For each fixed first-stage
batch, the count has law `Binomial(n, smoothedProb f σ x c_A)`. CERTIFY returns
`some (c_A, σ * cdfQuantile (gaussianReal 0 1) L)` exactly when `1 / 2 < L`, and otherwise
returns `none`. Both batches consist of independent standard Gaussian noises, transformed
to `x + σ • z`. The unconditional probability of returning a certificate for which `c_A`
fails to be the unique most probable class at some perturbation of norm strictly less
than the returned radius is at most `α`; ties count as failures of uniqueness.

Source: J. M. Cohen, E. Rosenfeld, and J. Z. Kolter, *Certified adversarial robustness via
randomized smoothing*, ICML 2019, PMLR 97, 1310–1320, Proposition 2 and Section 3.2,
https://proceedings.mlr.press/v97/cohen19c.html. -/
theorem_wanted certify_failure_probability_le {d n₀ n : ℕ} {Y : Type*}
    [Fintype Y] [Nonempty Y] [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (f : EuclideanSpace ℝ (Fin d) → Y) (hf : Measurable f)
    (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hn₀ : 1 ≤ n₀) (hn : 1 ≤ n)
    (select : (Fin n₀ → Y) → Y)
    (hselect : ∀ (labels : Fin n₀ → Y) (c : Y),
      (Finset.univ.filter fun i => labels i = c).card ≤
        (Finset.univ.filter fun i => labels i = select labels).card) :
    let P := (Measure.pi fun _ : Fin n₀ => stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d)))
    let c_A := fun z₀ : Fin n₀ → EuclideanSpace ℝ (Fin d) =>
      select (fun i => f (x + σ • z₀ i))
    let N_A := fun z : (Fin n₀ → EuclideanSpace ℝ (Fin d)) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) =>
      (Finset.univ.filter fun i => f (x + σ • z.2 i) = c_A z.1).card
    let L := fun z => clopperPearsonLower n (N_A z) (2 * α)
    let certify := fun z => if 1 / 2 < L z then
      some (c_A z.1, σ * cdfQuantile (gaussianReal 0 1) (L z)) else none
    (∀ z₀ : Fin n₀ → EuclideanSpace ℝ (Fin d), ∃ p : unitInterval,
      (p : ℝ) = smoothedProb f σ x (c_A z₀) ∧
        HasLaw (fun z₁ => N_A (z₀, z₁)) (binomial n p)
          (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
    P.real {z | ∃ (a : Y) (R : ℝ), certify z = some (a, R) ∧
      ∃ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ < R ∧
        ∃ c : Y, c ≠ a ∧ smoothedProb f σ (x + δ) a ≤ smoothedProb f σ (x + δ) c} ≤ α

end Cslib.MachineLearning.Robustness
