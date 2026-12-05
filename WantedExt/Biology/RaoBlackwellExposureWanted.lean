/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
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
Gaussian law whose mean is not `β_Xj`.

Drawing independent pseudo-noise `Z_j ~ N(0, η²)` and selecting
`S_λ = {j : |β̂_Xj / σ_Xj + Z_j| > λ}` with `s_λ = |S_λ|` removes the curse.
With `φ, Φ` the standard normal density and distribution function and
`A_{j,±} = -β̂_Xj / (σ_Xj η) ± λ / η`, the Rao–Blackwellized estimator
`β̂_Xj,RB = β̂_Xj - (σ_Xj / η) (φ(A_+) - φ(A_-)) / (1 - Φ(A_+) + Φ(A_-))`
is unbiased for `β_Xj` conditional on selection, with plug-in variance
`σ̂²_Xj,RB = σ²_Xj [1 - (A_+ φ(A_+) - A_- φ(A_-)) / (η² (1 - Φ(A_+) + Φ(A_-)))
+ ((φ(A_+) - φ(A_-)) / (1 - Φ(A_+) + Φ(A_-)))² / η²]`.
The denominator `1 - Φ(A_+) + Φ(A_-)` is the selection probability
`P(j ∈ S_λ | β̂_Xj)`. The recommended default is `η = 0.5`.

The formalization fixes one SNP (subscripts dropped); the SNPs are independent.
It supplies the standard hypotheses the page leaves implicit: positive `σ`
and `η`, a nonnegative selection cutoff `λ ≥ 0`, measurability of the estimate
and the pseudo-noise, integrability of the estimator and of the plug-in variance
under the conditional law, square-integrability of the estimator, and positive
selection probability.

Sources: Z. Xie, W. Zhang, J. Wang, C. Wu, "Winner's Curse Free Robust
Mendelian Randomization with Summary Data", Journal of the American Statistical
Association (2026), Section 2 (winner's curse bias) and Section 3.2 (randomized
instrument selection and the Rao–Blackwellized estimator and its variance),
https://doi.org/10.1080/01621459.2025.2587321, building on Ma, Wang and Wu (2023).
-/

@[expose] public section

namespace WantedExt.Biology.RaoBlackwellExposureWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The standard normal density `φ(t) = exp(-t² / 2) / √(2π)`. -/
noncomputable def stdNormalPDF (t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- The standard normal distribution function `Φ`, as the `N(0, 1)` mass of `Iic t`. -/
noncomputable def stdNormalCDF (t : ℝ) : ℝ :=
  (gaussianReal 0 1 (Iic t)).toReal

/-- The upper rescaled selection cutoff `A₊ = -x / (ση) + λ / η` for an observed
exposure estimate `x`, known standard error `σ`, randomization scale `η`, and
threshold `λ`. Division is totalized (division by zero equals zero); the theorem
assumes `σ > 0` and `η > 0`. -/
noncomputable def cutPlus (σ η lam x : ℝ) : ℝ := -x / (σ * η) + lam / η

/-- The lower rescaled selection cutoff `A₋ = -x / (ση) - λ / η`. Division is
totalized; the theorem assumes `σ > 0` and `η > 0`. -/
noncomputable def cutMinus (σ η lam x : ℝ) : ℝ := -x / (σ * η) - lam / η

/-- The conditional selection probability `1 - Φ(A₊) + Φ(A₋)` given the exposure
estimate `x`; this is the denominator of the Rao–Blackwellized estimator.
For `λ ≥ 0` this equals the `N(0, η²)` mass of the selection slice
(see the theorem); for `λ < 0` the two tails overlap and the formula
double-counts. -/
noncomputable def selectionProb (σ η lam x : ℝ) : ℝ :=
  1 - stdNormalCDF (cutPlus σ η lam x) + stdNormalCDF (cutMinus σ η lam x)

/-- The Rao–Blackwellized exposure estimate
`β̂_RB = x - (σ / η) (φ(A₊) - φ(A₋)) / (1 - Φ(A₊) + Φ(A₋))`. -/
noncomputable def raoBlackwellEstimate (σ η lam x : ℝ) : ℝ :=
  x - σ / η * (stdNormalPDF (cutPlus σ η lam x) - stdNormalPDF (cutMinus σ η lam x)) /
    selectionProb σ η lam x

/-- The plug-in variance of the Rao–Blackwellized exposure estimate,
`σ² [1 - (A₊ φ(A₊) - A₋ φ(A₋)) / (η² (1 - Φ(A₊) + Φ(A₋)))
+ ((φ(A₊) - φ(A₋)) / (1 - Φ(A₊) + Φ(A₋)))² / η²]`.
Its conditional expectation given selection is the conditional variance of
`raoBlackwellEstimate` (see the theorem). -/
noncomputable def raoBlackwellVariance (σ η lam x : ℝ) : ℝ :=
  σ ^ 2 * (1 - (cutPlus σ η lam x * stdNormalPDF (cutPlus σ η lam x) -
      cutMinus σ η lam x * stdNormalPDF (cutMinus σ η lam x)) / η ^ 2 /
      selectionProb σ η lam x +
    ((stdNormalPDF (cutPlus σ η lam x) - stdNormalPDF (cutMinus σ η lam x)) /
      selectionProb σ η lam x) ^ 2 / η ^ 2)

/-- The recommended default randomization scale `η = 0.5` (Xie et al., Section 3.2). -/
noncomputable def defaultRandomization : ℝ := 1 / 2

/-- The randomized selection event `{ω | |X ω / σ + Z ω| > λ}` for an exposure
estimate `X` and pseudo-noise `Z`: the selected set `S_λ` at one SNP. -/
def selectedSet {Ω : Type*} (X Z : Ω → ℝ) (σ lam : ℝ) : Set Ω :=
  {ω | |X ω / σ + Z ω| > lam}

/-- **Rao–Blackwellized exposure effect under randomized instrument selection.**
Let the exposure estimate `X ~ N(β, σ²)` with known `σ > 0` be independent of
pseudo-noise `Z ~ N(0, η²)` with `η > 0`, and select when `|X / σ + Z| > λ`
with nonnegative cutoff `λ ≥ 0`.
Then the Rao–Blackwellized estimator `raoBlackwellEstimate` is unbiased for `β`
conditional on selection; the denominator `selectionProb σ η lam x` equals
the selection probability given `X = x`, that is, the `N(0, η²)` mass of the
selection slice; and the plug-in variance `raoBlackwellVariance` has
conditional expectation given selection equal to the conditional variance of
the estimator. The recommended default is `η = 0.5` (`defaultRandomization`).

Source: Z. Xie, W. Zhang, J. Wang, C. Wu, "Winner's Curse Free Robust Mendelian
Randomization with Summary Data", Journal of the American Statistical Association
(2026), Sections 2 and 3.2, https://doi.org/10.1080/01621459.2025.2587321. -/
theorem_wanted rao_blackwell_exposure_unbiased {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z : Ω → ℝ) (β σ η lam : ℝ)
    (hσ : 0 < σ) (hη : 0 < η) (hlam : 0 ≤ lam)
    (hX : HasLaw X (gaussianReal β ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩) P)
    (hindep : IndepFun X Z P)
    (hmeasX : Measurable X) (hmeasZ : Measurable Z)
    (hpos : 0 < P (selectedSet X Z σ lam))
    (hint : Integrable (fun ω => raoBlackwellEstimate σ η lam (X ω))
      (cond P (selectedSet X Z σ lam)))
    (hmem : MemLp (fun ω => raoBlackwellEstimate σ η lam (X ω)) 2
      (cond P (selectedSet X Z σ lam)))
    (hintVar : Integrable (fun ω => raoBlackwellVariance σ η lam (X ω))
      (cond P (selectedSet X Z σ lam))) :
    (∫ ω, raoBlackwellEstimate σ η lam (X ω) ∂(cond P (selectedSet X Z σ lam)) = β) ∧
    (∀ x : ℝ, selectionProb σ η lam x =
      ((gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩) {z : ℝ | |x / σ + z| > lam}).toReal) ∧
    ∫ ω, raoBlackwellVariance σ η lam (X ω) ∂(cond P (selectedSet X Z σ lam)) =
      ProbabilityTheory.variance (fun ω => raoBlackwellEstimate σ η lam (X ω))
        (cond P (selectedSet X Z σ lam))

end WantedExt.Biology.RaoBlackwellExposureWanted
