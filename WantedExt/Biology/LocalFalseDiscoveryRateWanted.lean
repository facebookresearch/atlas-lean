/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.AdaptiveShrinkage

@[expose] public section

namespace WantedExt.Biology.LocalFalseDiscoveryRateWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The **local false discovery rate** for one effect: the posterior probability that the effect
is exactly zero, given the observed estimate `x` with standard error `s` at weights `π`. -/
noncomputable def lfdr (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) : ℝ :=
  (AdaptiveShrinkageWanted.posterior K σ π s x {0}).toReal

/-- The **local false sign rate** for one effect: the smaller of the posterior probabilities of
the effect being nonnegative and nonpositive, i.e. the posterior probability of getting the sign
wrong if forced to declare it positive or negative. -/
noncomputable def lfsr (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) : ℝ :=
  min ((AdaptiveShrinkageWanted.posterior K σ π s x {b | 0 ≤ b}).toReal)
    ((AdaptiveShrinkageWanted.posterior K σ π s x {b | b ≤ 0}).toReal)

/-- The posterior probability of a sign error for one effect under a declared sign: declaring
positive errs on `{b | b ≤ 0}` and declaring negative errs on `{b | 0 ≤ b}`; both include the
null `b = 0`, where any sign declaration is wrong. -/
noncomputable def signErrorProb (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) (declarePositive : Bool) : ℝ :=
  if declarePositive = true then
    (AdaptiveShrinkageWanted.posterior K σ π s x {b | b ≤ 0}).toReal
  else
    (AdaptiveShrinkageWanted.posterior K σ π s x {b | 0 ≤ b}).toReal

/-- The mean local false sign rate over a set `Γ` of effects with declared signs. -/
noncomputable def meanLFSR (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (x : Fin J → ℝ) (π : Fin (K + 1) → ℝ)
    (Γ : Finset (Fin J)) : ℝ :=
  (Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, lfsr K σ π (s j) (x j)

/-- **Bounds on the local false sign rate and optimality of its mean.**
In the adaptive shrinkage model with fitted weights `πHat`, each effect's local false discovery rate
`lfdr` (posterior probability of a null effect) and local false sign rate `lfsr` (posterior
probability of a wrong sign declaration) satisfy `lfdr ≤ lfsr ≤ 1/2 + 1/2 * lfdr`. For a nonempty
set `Γ` of effects with declared signs, the mean `lfsr` over `Γ` is the least posterior mean
sign-error rate over `Γ` that a choice of sign declarations achieves, and some choice attains it.

The posterior-probability notation of the source is rendered by assuming each posterior is a
probability measure (`hprob`); nonemptiness of `Γ` is supplied so the mean is well defined.

Source: M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294,
https://doi.org/10.1093/biostatistics/kxw041, Section 2, Equations (2.1)–(2.8). The source defines
`lfdr` and `lfsr` (Equations (2.6) and (2.7)), notes `lfdr ≤ lfsr`, and gives an average over `Γ`
(Equation (2.8)) as an estimate of the proportion of sign errors; the upper bound
`lfsr ≤ 1/2 + 1/2 * lfdr` and the optimality of the mean `lfsr` over sign declarations are not
stated there. -/
public theorem_wanted local_false_discovery_sign_rates
    (J K : ℕ)
    (σ : Fin (K + 1) → ℝ≥0) (hσ₀ : σ 0 = 0) (hσ : StrictMono σ)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j)
    (πHat : Fin (K + 1) → ℝ)
    (hπHat : πHat ∈ AdaptiveShrinkageWanted.simplex K)
    (x : Fin J → ℝ)
    (hprob : ∀ j, IsProbabilityMeasure
      (AdaptiveShrinkageWanted.posterior K σ πHat (s j) (x j))) :
    (∀ j, lfdr K σ πHat (s j) (x j) ≤ lfsr K σ πHat (s j) (x j) ∧
      lfsr K σ πHat (s j) (x j)
        ≤ 1 / 2 + 1 / 2 * lfdr K σ πHat (s j) (x j)) ∧
    ∀ Γ : Finset (Fin J), Γ.Nonempty →
      (∀ δ : Fin J → Bool, meanLFSR J K σ s x πHat Γ ≤
        (Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, signErrorProb K σ πHat (s j) (x j) (δ j)) ∧
      ∃ δ : Fin J → Bool, meanLFSR J K σ s x πHat Γ =
        (Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, signErrorProb K σ πHat (s j) (x j) (δ j)

end WantedExt.Biology.LocalFalseDiscoveryRateWanted
