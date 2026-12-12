/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting

/-!
# Mating probability of polygamous macroparasites

A host carries a random number `W` of parasites with mass function `pₙ`, and each parasite is
independently female with probability `α` and male with probability `β = 1 - α`. This module
defines the joint and marginal laws of the female and male counts `F` and `M = W - F`, their
moments, the mean number of fertilised females under polygamous mating (one male fertilises every
female in its host) and the mating probability of a female, and states the formulas of Lopez and
Aparicio for them, with the Poisson and negative-binomial examples.

## Main definitions

* `jointSexPMF`, `femalePMF`, `malePMF`: the laws of `(F, M)`, `F` and `M`.
* `fertilisedFemaleMean`, `matingProbability`: the mean number of fertilised females per host and
  the mating probability `φ`.

## Main statements

* `polygamousMacroparasite_matingProbability`: `G_F(s) = G(β + α s)`, the mean and variance of `F`,
  independence of `F` and `M` exactly for a Poisson burden, and `φ = 1 - G'(α) / m`.

## References

* G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile Egg
  Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
  https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Sections 2, 3 and 5.1--5.2.
-/

@[expose] public section

namespace WantedExt.Biology.PolygamousMacroparasiteMatingProbabilityWanted

open scoped BigOperators NNReal
open ProbabilityTheory MeasureTheory

noncomputable section

/-- A probability mass function `(pₙ)` on `ℕ` for the number of parasites per host: nonnegative
masses summing to `1`.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2. -/
def IsBurdenLaw (p : ℕ → ℝ) : Prop := (∀ n, 0 ≤ p n) ∧ HasSum p 1

/-- The probability generating function `G(s) = ∑ₙ pₙ sⁿ` of a mass function on `ℕ`.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2. -/
def pgf (p : ℕ → ℝ) (s : ℝ) : ℝ := ∑' n, p n * s ^ n

/-- The mean `m = ∑ₙ n pₙ` of a mass function on `ℕ`.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2. -/
def burdenMean (p : ℕ → ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * p n

/-- The variance `σ_W² = ∑ₙ (n - m)² pₙ` of a mass function on `ℕ` with mean `m`.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2, eq. (2). -/
def burdenVariance (p : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) - burdenMean p) ^ 2 * p n

/-- The derivative series `G'(s) = ∑ₙ n pₙ sⁿ⁻¹` of the generating function (the `n = 0` term is
zero).

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 3.1. -/
def pgfDeriv (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * p n * s ^ (n - 1)

/-- The joint mass `P(F = f, M = m) = p_{f+m} C(f+m, f) αᶠ (1 - α)ᵐ` of the female and male counts
when the total burden has law `p` and each parasite is independently female with probability `α`.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2, eq. (1). -/
def jointSexPMF (p : ℕ → ℝ) (alpha : ℝ) (f m : ℕ) : ℝ :=
  p (f + m) * Nat.choose (f + m) f * alpha ^ f * (1 - alpha) ^ m

/-- The mass function `P(F = f) = ∑ₘ P(F = f, M = m)` of the number of female parasites.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2, eq. (1). -/
def femalePMF (p : ℕ → ℝ) (alpha : ℝ) (f : ℕ) : ℝ :=
  ∑' m : ℕ, jointSexPMF p alpha f m

/-- The mass function `P(M = m) = ∑_f P(F = f, M = m)` of the number of male parasites.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2. -/
def malePMF (p : ℕ → ℝ) (alpha : ℝ) (m : ℕ) : ℝ :=
  ∑' f : ℕ, jointSexPMF p alpha f m

/-- The mean `μ_F = ∑_f f P(F = f)` of the number of female parasites.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2, eq. (2). -/
def femaleMean (p : ℕ → ℝ) (alpha : ℝ) : ℝ :=
  ∑' f : ℕ, (f : ℝ) * femalePMF p alpha f

/-- The variance `σ_F² = ∑_f (f - μ_F)² P(F = f)` of the number of female parasites.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2, eq. (2). -/
def femaleVariance (p : ℕ → ℝ) (alpha : ℝ) : ℝ :=
  ∑' f : ℕ, ((f : ℝ) - femaleMean p alpha) ^ 2 * femalePMF p alpha f

/-- The mean number of fertilised females per host, `E[F 𝟙{M ≥ 1}]`. Mating is polygamous: the
females of a host are all fertilised exactly when it holds at least one male.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 3.1, eq. (3). -/
def fertilisedFemaleMean (p : ℕ → ℝ) (alpha : ℝ) : ℝ :=
  ∑' f : ℕ, (f : ℝ) * ∑' m : ℕ, if m = 0 then 0 else jointSexPMF p alpha f m

/-- The mating probability `φ` of a female: the mean number of fertilised females per host divided
by the mean number of females per host.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 3.2. -/
def matingProbability (p : ℕ → ℝ) (alpha : ℝ) : ℝ :=
  fertilisedFemaleMean p alpha / femaleMean p alpha

/-- The female and male counts are independent: their joint mass factorises,
`P(F = f, M = m) = P(F = f) P(M = m)` for all `f, m`.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2. -/
def SexCountsIndependent (p : ℕ → ℝ) (alpha : ℝ) : Prop :=
  ∀ f m, jointSexPMF p alpha f m = femalePMF p alpha f * malePMF p alpha m

/-- The negative binomial mass function with mean `m` and aggregation parameter `k`,
`Γ(k + n) / (Γ(n + 1) Γ(k)) (k / (k + m))ᵏ (m / (k + m))ⁿ`, written with MathlibExt's
`negBinomialPMF` at success probability `k / (k + m)`.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 5.2, eq. (15). -/
def negativeBinomialLaw (m k : ℝ) (n : ℕ) : ℝ :=
  negBinomialPMF k (k / (k + m)) n

/-- **Mating probability of polygamous macroparasites.** Let `pₙ` be the law of the parasite
burden `W`, with finite positive mean `m` and generating function `G`, and mark each parasite
independently female with probability `α ∈ (0, 1)`, writing `β = 1 - α`; `F` and `M = W - F` are
the female and male counts. Then:

* `G_F(s) = G(β + α s)` for `|s| ≤ 1`, and `μ_F = α m`;
* if `W` has a finite second moment, `σ_F² = α² σ_W² + α β m`, hence
  `σ_F² / μ_F = α σ_W² / m + β`;
* `F` and `M` are independent exactly when the burden is Poisson;
* polygamous mating gives the mean number of fertilised females `α m - α G'(α)` per host and the
  mating probability `φ = 1 - G'(α) / m`;
* a Poisson burden of mean `r` gives `φ = 1 - exp(-β r)`;
* a negative-binomial burden of mean `m` and aggregation `k > 0` gives
  `φ = 1 - (1 + β m / k)^{-(k+1)}`.

The source asserts that `F` and `M` are dependent; the exception of a Poisson burden is the
classical splitting property of the Poisson law.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2 (eqs. (1)–(2)),
Section 3 (eqs. (3)–(4)) and Sections 5.1–5.2. -/
theorem_wanted polygamousMacroparasite_matingProbability (p : ℕ → ℝ) (alpha : ℝ)
    (hp : IsBurdenLaw p) (halpha : 0 < alpha ∧ alpha < 1)
    (hfirst : Summable fun n : ℕ => (n : ℝ) * p n) (hm : 0 < burdenMean p) :
    (∀ s, |s| ≤ 1 → pgf (femalePMF p alpha) s = pgf p (1 - alpha + alpha * s)) ∧
      femaleMean p alpha = alpha * burdenMean p ∧
      ((Summable fun n : ℕ => (n : ℝ) ^ 2 * p n) →
        femaleVariance p alpha =
            alpha ^ 2 * burdenVariance p + alpha * (1 - alpha) * burdenMean p ∧
          femaleVariance p alpha / femaleMean p alpha =
            alpha * (burdenVariance p / burdenMean p) + (1 - alpha)) ∧
      (SexCountsIndependent p alpha ↔ ∃ r : ℝ≥0, ∀ n, p n = (poissonMeasure r).real {n}) ∧
      fertilisedFemaleMean p alpha =
        alpha * burdenMean p - alpha * pgfDeriv p alpha ∧
      matingProbability p alpha = 1 - pgfDeriv p alpha / burdenMean p ∧
      (∀ r : ℝ≥0, (∀ n, p n = (poissonMeasure r).real {n}) →
        matingProbability p alpha = 1 - Real.exp (-((1 - alpha) * r))) ∧
      ∀ k, 0 < k → p = negativeBinomialLaw (burdenMean p) k →
        matingProbability p alpha =
          1 - Real.rpow (1 + (1 - alpha) * burdenMean p / k) (-(k + 1))

end

end WantedExt.Biology.PolygamousMacroparasiteMatingProbabilityWanted
