/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import MathlibExt.Probability.DeMoivreLaplace
public import MathlibExt.Probability.DeMoivreLaplaceZeroOne

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace WantedExt.Biology.BeaconMembershipWanted

/-- The quantile `inf {t | u ≤ F_μ(t)}` of `μ` at level `u`: the generalized inverse of the
cumulative distribution function `F_μ` of `μ`. -/
noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  sInf {t : ℝ | u ≤ cdf μ t}

/-- **Beacon likelihood-ratio test reduces to counting yes answers.** The measurable binary
answers `X i` are independent under both hypotheses, with common no probabilities `D N` under
`P₀` and `δ * D (N - 1)` under `P₁`. Here `D m` is the probability that none of `m` genomes
carries the alternate allele and `δ` is the probability of a missing target allele. Natural
subtraction in `N - 1` is truncated. The nondegeneracy hypotheses keep all likelihood factors
positive and the null variance positive.

The likelihood ratio is oriented as null divided by alternative. Its logarithm is affine in
the yes count; a smaller alternative no probability makes its slope negative and reverses the
threshold inequality. Under the null, the count is binomial with yes probability `1 - D N`.
The exact upper-tail threshold has rejection probability at most `α`. Its standardized value
converges to the standard normal quantile, and the normal threshold has rejection probability
tending to `α`, rather than an exact finite-sample level guarantee. The normal limit is
`ProbabilityTheory.deMoivreLaplace_tendstoInDistribution_of_prob_zero` for the null answers.

Sources: M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, "Aftermath of Bustamante attack
on genomic beacon service", BMC Medical Genomics 10 (Suppl. 2) (2017), Eqs. (1)–(4) and (6),
https://doi.org/10.1186/s12920-017-0278-x; S. S. Shringarpure and C. D. Bustamante,
"Privacy risks from genomic data-sharing beacons", American Journal of Human Genetics 97
(2015), Material and Methods and Appendix A, https://doi.org/10.1016/j.ajhg.2015.09.010. -/
public theorem_wanted likelihoodRatioTest_reduces_to_yes_count
    {Ω : Type*} [MeasurableSpace Ω] (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (D : ℕ → ℝ) (N : ℕ) (δ : ℝ)
    (hind₀ : iIndepFun X P₀) (hH₀ : ∀ i, P₀.real {ω | X i ω = 0} = D N)
    (hind₁ : iIndepFun X P₁) (hH₁ : ∀ i, P₁.real {ω | X i ω = 0} = δ * D (N - 1))
    (hD0 : 0 < D N) (hD1 : D N < 1)
    (hδD0 : 0 < δ * D (N - 1)) (hδD1 : δ * D (N - 1) < 1) :
    let Λ : ℕ → (ℕ → ℝ) → ℝ := fun n x =>
      Real.log (P₀.real {ω | ∀ i < n, X i ω = x i} /
        P₁.real {ω | ∀ i < n, X i ω = x i})
    let B := Real.log (D N / (δ * D (N - 1)))
    let C := Real.log (δ * D (N - 1) * (1 - D N) / (D N * (1 - δ * D (N - 1))))
    let S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, X i ω
    (∀ (n : ℕ) (x : ℕ → ℝ), (∀ i < n, x i = 0 ∨ x i = 1) →
      Λ n x = ∑ i ∈ Finset.range n,
        (x i * Real.log ((1 - D N) / (1 - δ * D (N - 1))) +
          (1 - x i) * Real.log (D N / (δ * D (N - 1)))) ∧
      Λ n x = n * B + C * ∑ i ∈ Finset.range n, x i) ∧
    (δ * D (N - 1) < D N → C < 0 ∧
      ∀ (n : ℕ) (x : ℕ → ℝ) (t : ℝ), (∀ i < n, x i = 0 ∨ x i = 1) →
        (Λ n x < t ↔ (t - n * B) / C < ∑ i ∈ Finset.range n, x i)) ∧
    (∀ n k : ℕ, P₀.real {ω | S n ω = k} =
      n.choose k * (1 - D N) ^ k * D N ^ (n - k)) ∧
    TendstoInDistribution (fun n ω => deMoivreLaplaceStandardized X (1 - D N) n ω)
      atTop (id : ℝ → ℝ) (fun _ => P₀) (gaussianReal 0 1) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      let z := quantile (gaussianReal 0 1) (1 - α)
      let t' : ℕ → ℝ := fun n => quantile (P₀.map (S n)) (1 - α)
      (∀ n : ℕ, P₀.real {ω | t' n < S n ω} ≤ α ∧
        ∀ t < t' n, α < P₀.real {ω | t < S n ω}) ∧
      Tendsto (fun n : ℕ =>
        (t' n - n * (1 - D N)) / Real.sqrt (n * D N * (1 - D N))) atTop (𝓝 z) ∧
      Tendsto (fun n : ℕ =>
        P₀.real {ω | n * (1 - D N) + z * Real.sqrt (n * D N * (1 - D N)) < S n ω})
        atTop (𝓝 α)) ∧
    ((1.64 : ℝ) < quantile (gaussianReal 0 1) 0.95 ∧
      quantile (gaussianReal 0 1) 0.95 < 1.65)

end WantedExt.Biology.BeaconMembershipWanted
