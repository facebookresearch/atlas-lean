/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Distributions.BinomialThinning
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import MathlibExt.Probability.ProbabilityGeneratingFunction

/-!
# Mating probability of polygamous macroparasites

A host carries a random number `W` of parasites, and each parasite is independently female with
probability `α` and male with probability `β = 1 - α`. The number `F` of females is the binomial
thinning of `W`: the pair `(W, F)` has law `P.map W ⊗ₘ binomialKernel α` (MathlibExt's binomial
thinning API), so that given `W = n`, `F` has law `Bin(n, α)`; `M = W - F` is the number of
males. Mating is polygamous: one male fertilises every female in its host. This
module defines the mean number of fertilised females and the mating probability of a female, and
states the formulas of Lopez and Aparicio for them, with the moments of `F`, the independence of
`F` and `M` for a Poisson burden, and the Poisson and negative-binomial examples. Generating
functions are MathlibExt's `MathlibExt.Probability.pgf`.

## Main definitions

* `fertilisedFemaleMean`, `matingProbability`.

## Main statements

* `polygamousMacroparasite_matingProbability`.

## References

* G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile Egg
  Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
  https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Sections 2, 3, 5.1–5.2 and
  6.1.1.
-/

@[expose] public section

namespace WantedExt.Biology.PolygamousMacroparasiteMatingProbabilityWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability
open scoped NNReal unitInterval

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean number of fertilised females per host, `E[F 𝟙{M ≥ 1}]` with `M = W - F`: under
polygamous mating the females of a host are all fertilised exactly when it holds at least one
male.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 3.1, eq. (3). -/
def fertilisedFemaleMean (P : Measure Ω) (W F : Ω → ℕ) : ℝ :=
  ∫ ω, (if F ω < W ω then (F ω : ℝ) else 0) ∂P

/-- The mating probability `φ` of a female: the mean number of fertilised females per host
divided by the mean number `E[F]` of females per host.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 3.2. -/
def matingProbability (P : Measure Ω) (W F : Ω → ℕ) : ℝ :=
  fertilisedFemaleMean P W F / ∫ ω, (F ω : ℝ) ∂P

/-- **Mating probability of polygamous macroparasites.** Let $W$ be the number of parasites per
host on a probability space, with finite positive mean $m = E[W]$ and generating function
$G = G_W$, and let $F$ be its binomial thinning with probability $\alpha \in (0, 1)$: the pair
$(W, F)$ has law `P.map W ⊗ₘ binomialKernel α`, that is, each parasite is independently female
with probability $\alpha$. Let $M = W - F$ be the number of males and $\beta = 1 - \alpha$. Then:

* $G_F(s) = G(\beta + \alpha s)$ for $|s| \le 1$, and $E[F] = \alpha m$;
* if $W$ has a finite second moment, $\operatorname{Var} F = \alpha^2 \operatorname{Var} W +
  \alpha\beta m$, hence $\operatorname{Var} F / E[F] = \alpha \operatorname{Var} W / m + \beta$;
* $F$ and $M$ are independent exactly when $W$ is Poisson;
* under polygamous mating the mean number of fertilised females per host is
  $\alpha m - \alpha G'(\alpha)$, and the mating probability is $\phi = 1 - G'(\alpha)/m$;
* a Poisson burden of mean $r$ gives $\phi = 1 - e^{-\beta r}$;
* a negative-binomial burden of mean $m$ and aggregation $k > 0$ (`negBinomialMeasure k m`)
  gives $\phi = 1 - (1 + \beta m/k)^{-(k+1)}$.

The source states that $F$ and $M$ are dependent (Section 2) and that a Poisson burden gives
independent counts (Section 6.1.1), the splitting property of the Poisson law
(`poissonBinomialSplit_eq_prod` in MathlibExt); it does not prove the converse, that independence
forces a Poisson burden.

Source: G. M. Lopez and J. P. Aparicio, "Mathematical Modeling of Mating Probability and Fertile
Egg Production in Helminth Parasites", *Bulletin of Mathematical Biology* 86 (2024), 131,
https://doi.org/10.1007/s11538-024-01356-3; arXiv:2202.11552, Section 2 (eqs. (1)–(2)),
Section 3 (eqs. (3)–(4)), Sections 5.1–5.2 and Section 6.1.1. -/
theorem_wanted polygamousMacroparasite_matingProbability (P : Measure Ω)
    [IsProbabilityMeasure P] (W F : Ω → ℕ) (α : I) (hα : 0 < (α : ℝ) ∧ (α : ℝ) < 1)
    (hF : HasLaw (fun ω ↦ (W ω, F ω)) (P.map W ⊗ₘ binomialKernel α) P)
    (hW : Integrable (fun ω ↦ (W ω : ℝ)) P)
    (hm : 0 < ∫ ω, (W ω : ℝ) ∂P) :
    (∀ s : ℝ, |s| ≤ 1 → pgf F P s = pgf W P (1 - α + α * s)) ∧
      ∫ ω, (F ω : ℝ) ∂P = α * ∫ ω, (W ω : ℝ) ∂P ∧
      (MemLp (fun ω ↦ (W ω : ℝ)) 2 P →
        variance (fun ω ↦ (F ω : ℝ)) P =
            α ^ 2 * variance (fun ω ↦ (W ω : ℝ)) P + α * (1 - α) * ∫ ω, (W ω : ℝ) ∂P ∧
          variance (fun ω ↦ (F ω : ℝ)) P / ∫ ω, (F ω : ℝ) ∂P =
            α * (variance (fun ω ↦ (W ω : ℝ)) P / ∫ ω, (W ω : ℝ) ∂P) + (1 - α)) ∧
      (IndepFun F (fun ω ↦ W ω - F ω) P ↔ ∃ r : ℝ≥0, P.map W = poissonMeasure r) ∧
      fertilisedFemaleMean P W F =
        α * ∫ ω, (W ω : ℝ) ∂P - α * deriv (pgf W P) α ∧
      matingProbability P W F = 1 - deriv (pgf W P) α / ∫ ω, (W ω : ℝ) ∂P ∧
      (∀ r : ℝ≥0, P.map W = poissonMeasure r →
        matingProbability P W F = 1 - Real.exp (-((1 - α) * r))) ∧
      ∀ k : ℝ, 0 < k → P.map W = negBinomialMeasure k (∫ ω, (W ω : ℝ) ∂P) →
        matingProbability P W F =
          1 - Real.rpow (1 + (1 - α) * (∫ ω, (W ω : ℝ) ∂P) / k) (-(k + 1))

end

end WantedExt.Biology.PolygamousMacroparasiteMatingProbabilityWanted
