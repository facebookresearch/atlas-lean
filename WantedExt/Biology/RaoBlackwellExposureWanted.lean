/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

/-!
# Rao–Blackwellized exposure effect under randomized instrument selection

For independent SNPs `j = 1, …, p`, the exposure GWAS reports
`β̂_Xj ~ N(β_Xj, σ_Xj²)` with known `σ_Xj`. Selecting SNPs by
`|β̂_Xj / σ_Xj| > λ` and reusing `β̂_Xj` overestimates `|β_Xj|`
(winner's curse): conditional on selection, `β̂_Xj` follows a truncated
Gaussian law whose mean differs from `β_Xj` unless `β_Xj = 0`.

Drawing independent pseudo-noise `Z_j ~ N(0, η²)` and selecting
`S_λ = {j : |β̂_Xj / σ_Xj + Z_j| > λ}` with `s_λ = |S_λ|` removes the curse.
With `φ, Φ` the standard normal density and distribution function and
`A_{j,±} = -β̂_Xj / (σ_Xj η) ± λ / η`, the Rao–Blackwellized estimator
`β̂_Xj,RB = β̂_Xj - (σ_Xj / η) (φ(A_+) - φ(A_-)) / (1 - Φ(A_+) + Φ(A_-))`
is unbiased for `β_Xj` conditional on selection, and
`σ̂²_Xj,RB = σ²_Xj [1 - (A_+ φ(A_+) - A_- φ(A_-)) / (η² (1 - Φ(A_+) + Φ(A_-)))
+ ((φ(A_+) - φ(A_-)) / (1 - Φ(A_+) + Φ(A_-)))² / η²]`
has conditional mean, given selection, equal to the conditional variance of `β̂_Xj,RB`.
The denominator `1 - Φ(A_+) + Φ(A_-)` is the selection probability
`P(j ∈ S_λ | β̂_Xj)`. The recommended default is `η = 0.5`.

The formalization fixes one SNP (subscripts dropped); the SNPs are independent.
Its supplied hypotheses are `σ > 0`, `η > 0`, `λ ≥ 0` and measurability of the
estimate and the pseudo-noise. `φ` is `gaussianPDFReal 0 1` and `Φ` is
`cdf (gaussianReal 0 1)`.

Sources: Z. Xie, W. Zhang, J. Wang, C. Wu, "Winner's Curse Free Robust
Mendelian Randomization with Summary Data", Journal of the American Statistical
Association (2026), Section 2 (winner's curse bias) and Section 3.2 (randomized
instrument selection and the Rao–Blackwellized estimator and its variance),
https://doi.org/10.1080/01621459.2025.2587321; X. Ma, J. Wang, C. Wu, "Breaking the
winner's curse in Mendelian randomization: Rerandomized inverse variance weighted estimator",
Annals of Statistics 51(1) (2023), 211–232, https://doi.org/10.1214/22-AOS2247, Lemmas 1
and 3 (numbering of arXiv:2302.10470).
-/

@[expose] public section

namespace WantedExt.Biology.RaoBlackwellExposureWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The upper rescaled selection cutoff `A₊ = -x / (ση) + λ / η` for an observed exposure estimate
`x`, known standard error `σ`, randomization scale `η`, and threshold `λ`, with `x / 0 = 0` (Xie et
al. 2026, Section 3.2). -/
noncomputable def cutPlus (σ η lam x : ℝ) : ℝ := -x / (σ * η) + lam / η

/-- The lower rescaled selection cutoff `A₋ = -x / (ση) - λ / η` for an observed exposure estimate
`x`, known standard error `σ`, randomization scale `η`, and threshold `λ`, with `x / 0 = 0` (Xie et
al. 2026, Section 3.2). -/
noncomputable def cutMinus (σ η lam x : ℝ) : ℝ := -x / (σ * η) - lam / η

/-- For an observed exposure estimate `x`, a known standard error `σ`, a randomization scale `η`
and a threshold `λ`, the function `1 - Φ(A₊) + Φ(A₋)`, where `Φ` is the standard normal
distribution function, `A₊ = -x / (ση) + λ / η` and `A₋ = -x / (ση) - λ / η`, with `x / 0 = 0`:
the denominator of the Rao–Blackwellized exposure estimate (Xie et al. 2026, Section 3.2). -/
noncomputable def selectionProb (σ η lam x : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) (cutPlus σ η lam x) + cdf (gaussianReal 0 1) (cutMinus σ η lam x)

/-- For an observed exposure estimate `x`, a known standard error `σ`, a randomization scale `η`
and a threshold `λ`, the Rao–Blackwellized exposure estimate
`β̂_RB = x - (σ / η) (φ(A₊) - φ(A₋)) / (1 - Φ(A₊) + Φ(A₋))`, where `φ` and `Φ` are the standard
normal density and distribution function, `A₊ = -x / (ση) + λ / η` and `A₋ = -x / (ση) - λ / η`,
with `x / 0 = 0`; for `η = 0` the estimate is therefore `x` (Xie et al. 2026, Section 3.2). -/
noncomputable def raoBlackwellEstimate (σ η lam x : ℝ) : ℝ :=
  x - σ / η * (gaussianPDFReal 0 1 (cutPlus σ η lam x) -
    gaussianPDFReal 0 1 (cutMinus σ η lam x)) / selectionProb σ η lam x

/-- For an observed exposure estimate `x`, a known standard error `σ`, a randomization scale `η`
and a threshold `λ`, the variance estimate
`σ² [1 - (A₊ φ(A₊) - A₋ φ(A₋)) / (η² (1 - Φ(A₊) + Φ(A₋)))
+ ((φ(A₊) - φ(A₋)) / (1 - Φ(A₊) + Φ(A₋)))² / η²]`, where `φ` and `Φ` are the standard normal
density and distribution function, `A₊ = -x / (ση) + λ / η` and `A₋ = -x / (ση) - λ / η`, with
`x / 0 = 0`; for `η = 0` the variance estimate is therefore `σ²` (Xie et al. 2026, Section 3.2).
Its conditional mean given selection is the conditional variance of the Rao–Blackwellized
exposure estimate, as stated in "Rao–Blackwellized exposure effect under randomized instrument
selection". -/
noncomputable def raoBlackwellVariance (σ η lam x : ℝ) : ℝ :=
  σ ^ 2 * (1 - (cutPlus σ η lam x * gaussianPDFReal 0 1 (cutPlus σ η lam x) -
      cutMinus σ η lam x * gaussianPDFReal 0 1 (cutMinus σ η lam x)) / η ^ 2 /
      selectionProb σ η lam x +
    ((gaussianPDFReal 0 1 (cutPlus σ η lam x) - gaussianPDFReal 0 1 (cutMinus σ η lam x)) /
      selectionProb σ η lam x) ^ 2 / η ^ 2)

/-- For random variables `X` and `Z` on a sample space `Ω`, a known standard error `σ` and a
threshold `λ`, the event that `|X(ω) / σ + Z(ω)| > λ`, with `x / 0 = 0`, so that for `σ = 0` it is
the event `|Z(ω)| > λ`: the randomized selection event `S_λ` at one SNP (Xie et al. 2026,
Section 3.2). -/
def selectedSet {Ω : Type*} (X Z : Ω → ℝ) (σ lam : ℝ) : Set Ω :=
  {ω | |X ω / σ + Z ω| > lam}

/-- **Rao–Blackwellized exposure effect under randomized instrument selection.**
Let the exposure estimate `X ~ N(β, σ²)` with known `σ > 0` be independent of
pseudo-noise `Z ~ N(0, η²)` with `η > 0`, and select when `|X / σ + Z| > λ`
with nonnegative cutoff `λ ≥ 0`.
Then the Rao–Blackwellized estimator `raoBlackwellEstimate` is unbiased for `β`
conditional on selection; the denominator `selectionProb σ η lam x` equals
the selection probability given `X = x`, that is, the `N(0, η²)` mass of the
selection slice; and the variance estimate `raoBlackwellVariance` has
conditional expectation given selection equal to the conditional variance of
the estimator.

Sources: the first conjunct, Z. Xie, W. Zhang, J. Wang, C. Wu, "Winner's Curse Free Robust
Mendelian Randomization with Summary Data", Journal of the American Statistical Association
(2026), Section 3.2, https://doi.org/10.1080/01621459.2025.2587321, and X. Ma, J. Wang, C. Wu,
"Breaking the winner's curse in Mendelian randomization: Rerandomized inverse variance weighted
estimator", Annals of Statistics 51(1) (2023), 211–232, https://doi.org/10.1214/22-AOS2247,
Lemma 1; the second conjunct, Ma, Wang and Wu, Section 5.2; the third conjunct, Ma, Wang and
Wu, Lemma 3 (numbering of arXiv:2302.10470). -/
theorem_wanted rao_blackwell_exposure_unbiased {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z : Ω → ℝ) (β σ η lam : ℝ)
    (hσ : 0 < σ) (hη : 0 < η) (hlam : 0 ≤ lam)
    (hX : HasLaw X (gaussianReal β ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩) P)
    (hindep : IndepFun X Z P)
    (hmeasX : Measurable X) (hmeasZ : Measurable Z) :
    (∫ ω, raoBlackwellEstimate σ η lam (X ω) ∂(cond P (selectedSet X Z σ lam)) = β) ∧
    (∀ x : ℝ, selectionProb σ η lam x =
      ((gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩) {z : ℝ | |x / σ + z| > lam}).toReal) ∧
    ∫ ω, raoBlackwellVariance σ η lam (X ω) ∂(cond P (selectedSet X Z σ lam)) =
      ProbabilityTheory.variance (fun ω => raoBlackwellEstimate σ η lam (X ω))
        (cond P (selectedSet X Z σ lam))

end WantedExt.Biology.RaoBlackwellExposureWanted
