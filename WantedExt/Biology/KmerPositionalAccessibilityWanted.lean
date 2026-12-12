/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.KmerPositionalAccessibility
public import MathlibExt.Probability.Statistics.PoissonLikelihood
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.Order.LocalExtr

@[expose] public section

namespace WantedExt.Biology.KmerPositionalAccessibilityWanted

open Domains.Biology.Omics.KmerPositionalAccessibility
open MathlibExt.Probability.Statistics
open scoped BigOperators Topology

/-- Poisson log-linear k-mer positional model of chromatin accessibility. Lengths run from
`1` to `K`, with ordered DNA words and `2 * M` effect columns at displacements `1 - M`
through `M`. The genome extends to every integer. Taking the finite observed set to be
`Finset.Icc (0 : ℤ) (N : ℤ)` for `N : ℕ` recovers the source's interval.

The positive rates have a linear log predictor and combine positional effects
multiplicatively. The independent Poisson law has log-likelihood equal to `logLikelihood`
minus the count-only log-factorial sum. The objective subtracts an effect-only ℓ₁ penalty;
the global offset is unpenalized. For `η ≥ 0` it is concave, every local maximum is global,
and a maximum exists if `η > 0` and some observed count is positive. The unpenalized effect
derivatives sum residuals over matching words, while the offset derivative is minus the
total residual because the predictor subtracts the offset. With a nonempty observed set
and all observed counts zero, the objective is negative everywhere, tends to zero along
zero effects and offset tending to positive infinity, and has no maximum. This last case
is a mathematical refinement of the source's model.

Source: T. Hashimoto, R. I. Sherwood, D. D. Kang et al., "A synergistic DNA logic predicts
genome-wide chromatin accessibility", Genome Research 26 (2016), 1430–1440,
https://doi.org/10.1101/gr.199778.115, Methods, "Model setup" and "Naive inference algorithm",
and Results, comparison with the nonsynergistic additive model. -/
public theorem_wanted poisson_kmer_positional_model (K M : ℕ) (genome : ℤ → Fin 4)
    (observed : Finset ℤ) (counts : ℤ → ℕ) (η : ℝ) (hη : 0 ≤ η) :
    (∀ p : Parameters K M, ∀ i : ℤ,
      0 < rate genome p i ∧
      rate genome p i = Real.exp (-p.2) *
        ∏ k : Fin K, ∏ d : Fin (2 * M),
          Real.exp (p.1 (⟨k, wordAt genome (k.val + 1) (i - offset d)⟩, d))) ∧
    (∀ p : Parameters K M, ∀ i : ℤ,
      Real.log (rate genome p i) = logRate genome i p) ∧
    (∀ p : Parameters K M,
      PoissonLikelihood.poissonLogLik (fun i : observed => rate genome p i)
          (fun i : observed => counts i) =
        logLikelihood genome observed counts p -
          ∑ i ∈ observed, Real.log (Nat.factorial (counts i) : ℝ)) ∧
    (∀ p : Parameters K M,
      Real.log ((MeasureTheory.Measure.pi fun i : observed =>
        ProbabilityTheory.poissonMeasure
          ⟨rate genome p i, (Real.exp_pos _).le⟩).real
            {fun i : observed => counts i}) =
        PoissonLikelihood.poissonLogLik (fun i : observed => rate genome p i)
          (fun i : observed => counts i)) ∧
    ConcaveOn ℝ Set.univ
      (penalizedLogLikelihood (K := K) (M := M) genome observed counts η) ∧
    (∀ p : Parameters K M,
      IsLocalMax (penalizedLogLikelihood genome observed counts η) p →
        IsMaxOn (penalizedLogLikelihood genome observed counts η) Set.univ p) ∧
    (0 < η → (∃ i ∈ observed, 0 < counts i) →
      ∃ p : Parameters K M,
        IsMaxOn (penalizedLogLikelihood genome observed counts η) Set.univ p) ∧
    (∀ (p : Parameters K M) (k : Fin K) (s : Fin (k.val + 1) → Fin 4)
        (d : Fin (2 * M)),
      HasDerivAt (fun t : ℝ =>
        logLikelihood genome observed counts (p + t • (Pi.single (⟨k, s⟩, d) 1, 0)))
        (∑ i ∈ observed with wordAt genome (k.val + 1) (i - offset d) = s,
          ((counts i : ℝ) - rate genome p i)) 0) ∧
    (∀ p : Parameters K M,
      HasDerivAt (fun t : ℝ => logLikelihood genome observed counts (p + t • (0, 1)))
        (-(∑ i ∈ observed, ((counts i : ℝ) - rate genome p i))) 0) ∧
    (observed.Nonempty → (∀ i ∈ observed, counts i = 0) →
      (∀ p : Parameters K M, penalizedLogLikelihood genome observed counts η p < 0) ∧
      Filter.Tendsto (fun t : ℝ =>
        penalizedLogLikelihood (K := K) (M := M) genome observed counts η (0, t))
        Filter.atTop (𝓝 0) ∧
      ¬ ∃ p : Parameters K M,
        IsMaxOn (penalizedLogLikelihood genome observed counts η) Set.univ p)

end WantedExt.Biology.KmerPositionalAccessibilityWanted
