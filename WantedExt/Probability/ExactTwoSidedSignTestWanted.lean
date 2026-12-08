/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Median
public import MathlibExt.Probability.BernoulliSumPmf
public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.PoissonWeakConvergence (binomialProbMeasure)

namespace WantedExt.Probability.ExactTwoSidedSignTestWanted

/-- Number of sample differences strictly above the hypothesized median. -/
noncomputable def positiveCount {n : ℕ} (x : Fin n → ℝ) (m₀ : ℝ) : ℕ :=
  (Finset.univ.filter fun i => m₀ < x i).card

/-- For natural numbers $n$ and $s$, let $B$ have the binomial distribution with $n$ trials and
success probability $1/2$. The exact two-sided sign-test p-value is $\Pr(|2B-n|\ge |2s-n|)$. -/
noncomputable def twoSidedPValue (n s : ℕ) : ℝ :=
  (binomialProbMeasure n ⟨1 / 2, by norm_num⟩ : Measure ℝ).real
    {x | |2 * x - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|}

/-- **Exact two-sided sign test for a median.** Let `D₁, …, Dₙ` be independent,
identically distributed measurable real differences on a probability space, with `n ≥ 1`
and continuous common law `ν`. Continuity is expressed by `NoAtoms ν`, so ties at the
hypothesized population median `m₀` have probability zero. If `IsMedian ν m₀`, the positive
count `S = #{i : Dᵢ > m₀}`, cast to `ℝ`, has the binomial law `Bin(n, 1/2)`.
For every observed count `0 ≤ s ≤ n`, its exact two-sided p-value is the probability
of `|2S - n| ≥ |2s - n|`, equivalently
`2⁻ⁿ ∑_{0 ≤ j ≤ n, |2j - n| ≥ |2s - n|} binom(n, j)`.
Measurability is explicit so these counts and events define random variables and probabilities.
The Bernoulli-sum ingredient is `ProbabilityTheory.bernoulli_sum_pmf_iid`.

Sources: C. Geyer, *Nonparametric Tests and Confidence Intervals*, §§1.1–1.2,
https://www.stat.umn.edu/geyer/old03/5102/notes/rank.pdf;
Penn State STAT 500, Lesson 11, “The Sign Test”,
https://online.stat.psu.edu/stat500/Lesson11. -/
theorem_wanted hasLaw_positiveCount_and_twoSidedPValue
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (D : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (D i)) (hIndep : iIndepFun D μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (hLaw : ∀ i, HasLaw (D i) ν μ) (m₀ : ℝ) (hMedian : IsMedian ν m₀) :
    HasLaw (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ))
      (binomialProbMeasure n ⟨1 / 2, by norm_num⟩ : Measure ℝ) μ ∧
    ∀ s : ℕ, s ≤ n →
      μ.real {ω | |2 * (positiveCount (fun i => D i ω) m₀ : ℝ) - (n : ℝ)| ≥
        |2 * (s : ℝ) - (n : ℝ)|} = twoSidedPValue n s ∧
      twoSidedPValue n s = (2 : ℝ)⁻¹ ^ n *
        ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j : ℕ => |2 * (j : ℝ) - (n : ℝ)| ≥ |2 * (s : ℝ) - (n : ℝ)|),
          (n.choose j : ℝ)

end WantedExt.Probability.ExactTwoSidedSignTestWanted
