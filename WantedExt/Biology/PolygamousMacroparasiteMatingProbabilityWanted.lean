/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting

/-!
# Mating probability of polygamous macroparasites

Sex thinning, fertilised-female counts and mating probabilities for a random parasite burden.
-/

@[expose] public section

namespace WantedExt.Biology.PolygamousMacroparasiteMatingProbabilityWanted

open scoped BigOperators
open ProbabilityTheory

noncomputable section

/-- A probability mass function for the total parasite burden. -/
def IsBurdenLaw (p : ℕ → ℝ) : Prop := (∀ n, 0 ≤ p n) ∧ HasSum p 1

/-- The probability generating function `G(s) = ∑ₙ pₙ sⁿ` of a burden law. -/
def pgf (p : ℕ → ℝ) (s : ℝ) : ℝ := ∑' n, p n * s ^ n

/-- The mean parasite burden `m = ∑ₙ n pₙ`. -/
def burdenMean (p : ℕ → ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * p n

/-- The burden variance `σ_W² = ∑ₙ (n - m)² pₙ`. -/
def burdenVariance (p : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) - burdenMean p) ^ 2 * p n

/-- The derivative series `G'(s) = ∑ₙ n pₙ sⁿ⁻¹`. The `n = 0` term is zero. -/
def pgfDeriv (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * p n * s ^ (n - 1)

/-- The joint probability that a host has `f` female and `m` male parasites when the total burden
has law `p` and every parasite is independently female with probability `alpha`. -/
def jointSexPMF (p : ℕ → ℝ) (alpha : ℝ) (f m : ℕ) : ℝ :=
  p (f + m) * Nat.choose (f + m) f * alpha ^ f * (1 - alpha) ^ m

/-- The marginal mass function of the number of female parasites. -/
def femalePMF (p : ℕ → ℝ) (alpha : ℝ) (f : ℕ) : ℝ :=
  ∑' m : ℕ, jointSexPMF p alpha f m

/-- The marginal mass function of the number of male parasites. -/
def malePMF (p : ℕ → ℝ) (alpha : ℝ) (m : ℕ) : ℝ :=
  ∑' f : ℕ, jointSexPMF p alpha f m

/-- The mean number of female parasites. -/
def femaleMean (p : ℕ → ℝ) (alpha : ℝ) : ℝ :=
  ∑' f : ℕ, (f : ℝ) * femalePMF p alpha f

/-- The variance of the female parasite count. -/
def femaleVariance (p : ℕ → ℝ) (alpha : ℝ) : ℝ :=
  ∑' f : ℕ, ((f : ℝ) - femaleMean p alpha) ^ 2 * femalePMF p alpha f

/-- Under polygamous mating, every female is fertilised exactly when at least one male is present.
This is the mean number of fertilised females per host. -/
def fertilisedFemaleMean (p : ℕ → ℝ) (alpha : ℝ) : ℝ :=
  ∑' f : ℕ, (f : ℝ) * ∑' m : ℕ, if m = 0 then 0 else jointSexPMF p alpha f m

/-- The mating probability of a female: mean fertilised females divided by mean females. -/
def matingProbability (p : ℕ → ℝ) (alpha : ℝ) : ℝ :=
  fertilisedFemaleMean p alpha / femaleMean p alpha

/-- Independence of the female and male counts, expressed by factorisation of their joint mass. -/
def SexCountsIndependent (p : ℕ → ℝ) (alpha : ℝ) : Prop :=
  ∀ f m, jointSexPMF p alpha f m = femalePMF p alpha f * malePMF p alpha m

/-- The Poisson mass function with mean `m`. -/
def poissonLaw (m : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-m) * m ^ n / Nat.factorial n

/-- The negative-binomial mass function with mean `m` and aggregation parameter `k`.
MathlibExt's second parameter is the success probability `k / (k + m)`. -/
def negativeBinomialLaw (m k : ℝ) (n : ℕ) : ℝ :=
  negBinomialPMF k (k / (k + m)) n

/-- **Mating probability of polygamous macroparasites.** Let `pₙ` be a parasite-burden law with
positive finite mean `m` and finite second moment. Independently mark every parasite female with
probability `α ∈ (0, 1)`, writing `β = 1 - α`, and let `F` and `M` be the resulting female and male
counts. Then:

* `G_F(s) = G(β + α s)` for `|s| ≤ 1`;
* `E[F] = α m`, `Var(F) = α² Var(W) + α β m`, and hence
  `Var(F) / E[F] = α Var(W) / m + β`;
* `F` and `M` are independent exactly when the burden law is Poisson;
* polygamous mating gives mean fertilised females `α m - α G'(α)` and mating probability
  `φ = 1 - G'(α) / m`;
* for a Poisson burden of mean `m`, `φ = 1 - exp(-β m)`;
* for a negative-binomial burden of mean `m` and aggregation `k > 0`,
  `φ = 1 - (1 + β m / k)^{-(k+1)}`.

Source: Gonzalo Maximiliano Lopez and Juan Pablo Aparicio, "Mathematical Modeling of Mating
Probability and Fertile Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology*
86 (2024), 131, https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Sections 2--3,
5.1--5.2 and 6.1.1, https://doi.org/10.48550/arXiv.2202.11552. -/
theorem_wanted polygamousMacroparasite_matingProbability (p : ℕ → ℝ) (alpha : ℝ)
    (hp : IsBurdenLaw p) (halpha : 0 < alpha ∧ alpha < 1)
    (hsecond : Summable fun n : ℕ => (n : ℝ) ^ 2 * p n) (hm : 0 < burdenMean p) :
    (∀ s, |s| ≤ 1 → pgf (femalePMF p alpha) s = pgf p (1 - alpha + alpha * s)) ∧
      femaleMean p alpha = alpha * burdenMean p ∧
      femaleVariance p alpha =
        alpha ^ 2 * burdenVariance p + alpha * (1 - alpha) * burdenMean p ∧
      femaleVariance p alpha / femaleMean p alpha =
        alpha * (burdenVariance p / burdenMean p) + (1 - alpha) ∧
      (SexCountsIndependent p alpha ↔
        ∃ lam ≥ 0, ∀ n, p n = poissonLaw lam n) ∧
      fertilisedFemaleMean p alpha =
        alpha * burdenMean p - alpha * pgfDeriv p alpha ∧
      matingProbability p alpha = 1 - pgfDeriv p alpha / burdenMean p ∧
      (p = poissonLaw (burdenMean p) →
        matingProbability p alpha = 1 - Real.exp (-(1 - alpha) * burdenMean p)) ∧
      ∀ k, 0 < k → p = negativeBinomialLaw (burdenMean p) k →
        matingProbability p alpha =
          1 - Real.rpow (1 + (1 - alpha) * burdenMean p / k) (-(k + 1))

end

end WantedExt.Biology.PolygamousMacroparasiteMatingProbabilityWanted
