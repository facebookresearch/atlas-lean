/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.DeMoivreLaplace
public import MathlibExt.Probability.Quantile
import Domains.Biology.StatisticalGenetics.AssociationTests.BeaconMembership
import MathlibExt.Probability.DeMoivreLaplaceZeroOne

/-!
# The beacon likelihood-ratio test reduces to counting yes answers

The likelihood ratio for independent measurable binary answers is affine in the yes count.
This module combines the beacon likelihood and quantile theorem with the De Moivre–Laplace
limit for answers specified by their no probability. It includes the negative-slope count
test, exact binomial probabilities, exact quantile minimality, both normal-threshold limits,
and the bound on the standard normal quantile at probability `0.95`.

Sources: M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, "Aftermath of Bustamante attack
on genomic beacon service", BMC Medical Genomics 10 (Suppl. 2) (2017), Eqs. (1)–(4) and (6),
https://doi.org/10.1186/s12920-017-0278-x; S. S. Shringarpure and C. D. Bustamante,
"Privacy risks from genomic data-sharing beacons", American Journal of Human Genetics 97
(2015), Material and Methods and Appendix A, https://doi.org/10.1016/j.ajhg.2015.09.010.
-/


@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Domains.Biology.StatisticalGenetics.BeaconYesCount

/-- **Beacon likelihood-ratio test reduces to counting yes answers.** The measurable binary
answers `X i` are independent under both hypotheses, with common no probabilities `D N` under
`P₀` and `δ * D (N - 1)` under `P₁`. Here `D m` is the probability that none of `m` genomes
carries the alternate allele and `δ` is the probability of a missing target allele. Natural
subtraction in `N - 1` is truncated. The nondegeneracy hypotheses keep all likelihood factors
positive and the null variance positive.

Write `p₀ = D N` and `p₁ = δ * D (N - 1)`. The log-likelihood ratio, null over alternative, of
answers `x₀, …, x_{n-1}` in `{0, 1}` is
`Λ = ∑ᵢ (xᵢ * log ((1 - p₀) / (1 - p₁)) + (1 - xᵢ) * log (p₀ / p₁)) = n * B + C * ∑ᵢ xᵢ`, with
`B = log (p₀ / p₁)` and `C = log (p₁ * (1 - p₀) / (p₀ * (1 - p₁)))`.
1. If `p₁ < p₀`, then `C < 0`, and `Λ < t` exactly when `(t - n * B) / C < ∑ᵢ xᵢ`.
2. Under `P₀` the yes count `S n = ∑_{i < n} X i` is binomial:
   `P₀ (S n = k) = choose n k * (1 - p₀) ^ k * p₀ ^ (n - k)`, and the standardized count
   (`deMoivreLaplaceStandardized X (1 - p₀) n`) converges in distribution to the standard normal
   law.
3. For `0 < α < 1`, let `t' n` be the `(1 - α)`-quantile of `S n` under `P₀` and `z` the standard
   normal `(1 - α)`-quantile. Then `P₀ (t' n < S n) ≤ α`, and `α < P₀ (t < S n)` for every
   `t < t' n`; `(t' n - n * (1 - p₀)) / √(n * p₀ * (1 - p₀))` tends to `z`; and the normal
   threshold `n * (1 - p₀) + z * √(n * p₀ * (1 - p₀))` has rejection probability tending to `α`,
   rather than an exact finite-sample level guarantee.
4. The standard normal `0.95`-quantile lies strictly between `1.64` and `1.65`.

Sources: M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, "Aftermath of Bustamante attack
on genomic beacon service", BMC Medical Genomics 10 (Suppl. 2) (2017), Eqs. (1)–(4) and (6),
https://doi.org/10.1186/s12920-017-0278-x; S. S. Shringarpure and C. D. Bustamante,
"Privacy risks from genomic data-sharing beacons", American Journal of Human Genetics 97
(2015), Material and Methods and Appendix A, https://doi.org/10.1016/j.ajhg.2015.09.010. -/
public theorem likelihoodRatioTest_reduces_to_yes_count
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
      let z := cdfQuantile (gaussianReal 0 1) (1 - α)
      let t' : ℕ → ℝ := fun n => cdfQuantile (P₀.map (S n)) (1 - α)
      (∀ n : ℕ, P₀.real {ω | t' n < S n ω} ≤ α ∧
        ∀ t < t' n, α < P₀.real {ω | t < S n ω}) ∧
      Tendsto (fun n : ℕ =>
        (t' n - n * (1 - D N)) / Real.sqrt (n * D N * (1 - D N))) atTop (𝓝 z) ∧
      Tendsto (fun n : ℕ =>
        P₀.real {ω | n * (1 - D N) + z * Real.sqrt (n * D N * (1 - D N)) < S n ω})
        atTop (𝓝 α)) ∧
    ((1.64 : ℝ) < cdfQuantile (gaussianReal 0 1) 0.95 ∧
      cdfQuantile (gaussianReal 0 1) 0.95 < 1.65)
    := by
  have h :=
    Domains.Biology.StatisticalGenetics.BeaconMembership.likelihoodRatioTest_reduces_to_yes_count
    hX h01 D N δ hind₀ hH₀ hind₁ hH₁
  have hlikelihood := h.1 ⟨hD0, hD1⟩ ⟨hδD0, hδD1⟩
  refine ⟨hlikelihood.1, hlikelihood.2.2, h.2.1, ?_, ?_, h.2.2.2⟩
  · exact deMoivreLaplace_tendstoInDistribution_of_prob_zero hX h01 hind₀ hH₀ hD0 hD1
  · intro α hα0 hα1
    have hthreshold := h.2.2.1 α hα0 hα1
    exact ⟨hthreshold.1, hthreshold.2 ⟨hD0, hD1⟩⟩

end Domains.Biology.StatisticalGenetics.BeaconYesCount
