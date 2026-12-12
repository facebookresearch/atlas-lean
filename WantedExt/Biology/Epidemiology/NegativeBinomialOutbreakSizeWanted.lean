/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic

/-!
# Outbreak size distribution under negative-binomial offspring

A single imported case starts a Galton–Watson branching process in which every case independently
causes a negative-binomial number of secondary cases with mean `R₀ > 0` and dispersion `k > 0`,
with probability generating function `(1 + R₀ (1 - s) / k)^(-k)`. Let `J ≥ 1` be the total number
of cases ever caused by the introduction, including the index case.

The offspring counts are an independent sequence `ξ₀, ξ₁, …` of random variables with the
negative-binomial law (`nbMass`). The total progeny is read off the exploration of the process, in
which the cases are processed one at a time: after `n` cases have been processed the number of
cases found but not yet processed is `1 + ξ₀ + ⋯ + ξ_{n-1} - n`, and `J` is the first `n ≥ 1` at
which it is `0` (`exploreSet`); the outbreak is unbounded when there is no such `n`.

The page's use of the distribution for importations (the local burden of `m` imported cases and
the likelihood-based estimates of a subcritical `R₀` from the Miami-Dade Zika data) is not stated.

Source: N. D. Grubaugh, J. T. Ladner, M. U. G. Kraemer et al., "Genomic epidemiology reveals
multiple introductions of Zika virus into the United States", Nature (2017), Methods
(branching-process model of introductions), <https://doi.org/10.1038/nature22400>.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NegativeBinomialOutbreakSizeWanted

open MeasureTheory ProbabilityTheory

/-- The negative-binomial mass `P(ξ = x) = Γ(k + x) / (Γ(k) x!) (k / (k + R₀))^k
(R₀ / (k + R₀))^x` with mean `R₀` and dispersion `k`, the law with probability generating
function `(1 + R₀ (1 - s) / k)^(-k)`.

Source: derived here from the probability generating function of the negative-binomial offspring
law in Grubaugh et al. (2017), Methods, <https://doi.org/10.1038/nature22400>; the mass function is
the standard one for that generating function and is not printed in the source. -/
noncomputable def nbMass (R₀ k : ℝ) (x : ℕ) : ℝ :=
  Real.Gamma (k + x) / (Real.Gamma k * (x.factorial : ℝ)) * (k / (k + R₀)) ^ k *
    (R₀ / (k + R₀)) ^ x

/-- The set of `n ≥ 1` such that, after `n` cases have been processed, no case found remains
unprocessed: `1 + ξ₀ + ⋯ + ξ_{n-1} = n`. The total progeny `J` is its least element.

Source: Grubaugh et al. (2017), Methods (branching-process model of introductions),
<https://doi.org/10.1038/nature22400>; the exploration-process form of the total progeny is the
standard one (the hitting-time formulation in the page's expansion). -/
def exploreSet {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ω : Ω) : Set ℕ :=
  {n | 1 ≤ n ∧ ∑ i ∈ Finset.range n, ξ i ω + 1 = n}

/-- **The outbreak size distribution under negative-binomial offspring.** Let `R₀, k > 0` and let
`ξ₀, ξ₁, …` be independent random variables with the negative-binomial law of mean `R₀` and
dispersion `k`.

1. The mass function `nbMass` has probability generating function `(1 + R₀ (1 - s) / k)^(-k)`
   on `[0, 1]`.
2. For `j ≥ 1`, `P(J = j) = Γ(k j + j - 1) / (Γ(k j) Γ(j + 1)) (R₀ / k)^(j-1) /
   (1 + R₀ / k)^(k j + j - 1)`.
3. For `R₀ ≤ 1` these probabilities sum to one (the outbreak is finite almost surely).
4. For `R₀ < 1` the mean outbreak size is `E[J] = 1 / (1 - R₀)`.
5. For `R₀ > 1` the probability of an unbounded outbreak is the missing mass
   `1 - Σ_j P(J = j)`.

Source: Grubaugh et al. (2017), Methods (branching-process model of introductions),
<https://doi.org/10.1038/nature22400>. -/
theorem_wanted negative_binomial_outbreak_size {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {R₀ k : ℝ} (hR : 0 < R₀) (hk : 0 < k)
    (ξ : ℕ → Ω → ℕ) (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ)
    (hlaw : ∀ i x, μ {ω | ξ i ω = x} = ENNReal.ofReal (nbMass R₀ k x)) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun x : ℕ => nbMass R₀ k x * s ^ x) ((1 + R₀ * (1 - s) / k) ^ (-k))) ∧
    (∀ j : ℕ, 1 ≤ j →
      (μ {ω | IsLeast (exploreSet ξ ω) j}).toReal =
        Real.Gamma (k * j + j - 1) / (Real.Gamma (k * j) * Real.Gamma (j + 1)) *
          (R₀ / k) ^ (j - 1) / (1 + R₀ / k) ^ (k * j + j - 1 : ℝ)) ∧
    (R₀ ≤ 1 → HasSum (fun j : ℕ => (μ {ω | IsLeast (exploreSet ξ ω) (j + 1)}).toReal) 1) ∧
    (R₀ < 1 → HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      (μ {ω | IsLeast (exploreSet ξ ω) (j + 1)}).toReal) (1 / (1 - R₀))) ∧
    (1 < R₀ → (μ {ω | ¬ (exploreSet ξ ω).Nonempty}).toReal =
      1 - ∑' j : ℕ, (μ {ω | IsLeast (exploreSet ξ ω) (j + 1)}).toReal)

end WantedExt.Biology.Epidemiology.NegativeBinomialOutbreakSizeWanted
