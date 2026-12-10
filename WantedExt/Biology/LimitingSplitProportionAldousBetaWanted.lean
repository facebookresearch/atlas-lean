/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Beta

@[expose] public section

namespace WantedExt.Biology.LimitingSplitProportionAldousBetaWanted

open MeasureTheory ProbabilityTheory Filter

/-- **Limiting root-split proportion in Aldous's beta-splitting model.**
For every real `β > -1`, the root of an `n`-leaf tree, `n ≥ 2`, splits into
subtrees of sizes `Lₙ` and `n - Lₙ`, with Aldous's split law (`hsplit`): on
`1 ≤ i ≤ n - 1`, the mass of `Lₙ = i` is
`BetaBinomial(n, β + 1, β + 1)(i) / (1 - 2 BetaBinomial(n, β + 1, β + 1)(0))`,
that is `Γ(β + i + 1) Γ(β + n - i + 1) / (aₙ(β) Γ(i + 1) Γ(n - i + 1))`, where
`aₙ(β)` normalizes the masses; outside this support the mass is zero.

Then `Lₙ / n` converges in distribution to the identity random variable under
`Beta(β + 1, β + 1)`. Its density on `0 < x < 1` is
`Γ(2β + 2) / Γ(β + 1)² * x^β * (1 - x)^β`.
The probability spaces and measurability of the leaf counts explicitly supply
the usual random-variable conditions; no coupling between tree sizes is required.
The split-law hypothesis applies only to `n ≥ 2`.

Sources: D. Aldous, "Probability distributions on cladograms", in *Random Discrete
Structures*, IMA Vol. Math. Appl. 76, Springer (1996), 1–18, for the split law and
Lemma 3 (the limit);
K. Bartoszek, "Limit distribution of the quartet balance index for Aldous's
(β ≥ 0)-model", Applicationes Mathematicae 47 (2020), 29–44,
https://doi.org/10.4064/am2385-6-2019; arXiv:1803.02136v3 (2019),
https://doi.org/10.48550/arXiv.1803.02136, Lemma 2.1, restating that limit.
The split-proportion limit holds for the full range `β > -1`. -/
public theorem_wanted tendsto_splitProportion_aldousBeta
    (β : ℝ) (hβ : -1 < β)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (L : (n : ℕ) → Ω n → ℕ)
    (hLmeas : ∀ n : ℕ, Measurable (L n))
    (hsplit : ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ,
      (P n).real ((L n) ⁻¹' {i}) =
        if 1 ≤ i ∧ i ≤ n - 1 then
          betaBinomialPMF n (β + 1) (β + 1) i /
            (1 - 2 * betaBinomialPMF n (β + 1) (β + 1) 0)
        else 0) :
    letI : IsProbabilityMeasure (betaMeasure (β + 1) (β + 1)) :=
      isProbabilityMeasureBeta (neg_lt_iff_pos_add.mp hβ) (neg_lt_iff_pos_add.mp hβ)
    TendstoInDistribution (fun n ω => (L n ω : ℝ) / (n : ℝ)) atTop
        (fun x : ℝ => x) P (betaMeasure (β + 1) (β + 1))
      ∧ ∀ x : ℝ, 0 < x → x < 1 →
        betaPDFReal (β + 1) (β + 1) x =
          Real.Gamma (2 * β + 2) / Real.Gamma (β + 1) ^ 2 *
            x ^ β * (1 - x) ^ β

end WantedExt.Biology.LimitingSplitProportionAldousBetaWanted
