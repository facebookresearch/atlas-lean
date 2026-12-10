/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.ProximalContamination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.VarianceRatioAdjustedScoreWanted

open Matrix MeasureTheory

/-- The score divided by the estimated standard deviation, with diagonal working weights `w`.
The fitted quantities and the positive variance-ratio estimate are held fixed. -/
noncomputable def adjustedScore {n : ℕ} (g residual w : Fin n → ℝ) (rHat : ℝ) : ℝ :=
  (g ⬝ᵥ residual) / Real.sqrt (rHat * (g ⬝ᵥ (diagonal w *ᵥ g)))

/-- The squared adjusted score is the existing mixed-model chi-squared statistic for working
covariance `W⁻¹` and transformed residual `W⁻¹ residual`, divided by the estimated variance
ratio. -/
theorem adjustedScore_sq_eq_mmChiSq {n : ℕ} (w g residual : Fin n → ℝ)
    (hw : (diagonal w).PosDef) (rHat : ℝ) (hrHat : 0 < rHat)
    (hg : 0 < g ⬝ᵥ (diagonal w *ᵥ g)) :
    adjustedScore g residual w rHat ^ 2 =
      MathlibExt.Biology.StatisticalGenetics.ProximalContamination.mmChiSq
        (diagonal w)⁻¹ g ((diagonal w)⁻¹ *ᵥ residual) / rHat := by
  have hdet := (Matrix.isUnit_iff_isUnit_det (diagonal w)).mp hw.isUnit
  let := Matrix.invertibleOfIsUnitDet (diagonal w) hdet
  unfold adjustedScore
    MathlibExt.Biology.StatisticalGenetics.ProximalContamination.mmChiSq
  rw [Matrix.inv_inv_of_invertible, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec,
    div_pow, Real.sq_sqrt (mul_pos hrHat hg).le]
  field_simp

/-- Sum values with their arithmetic costs, charging one addition per summand.
Reads and allocation are free in this unit arithmetic cost model. -/
noncomputable def sumWithCost {m : ℕ} (f : Fin m → ℝ × ℕ) : ℝ × ℕ :=
  (List.ofFn f).foldl (fun a b => (a.1 + b.1, a.2 + b.2 + 1)) (0, 0)

/-- Dot product with one multiplication and one accumulation addition per entry. -/
noncomputable def dotWithCost {m : ℕ} (x y : Fin m → ℝ) : ℝ × ℕ :=
  sumWithCost (fun i => (x i * y i, 1))

/-- Evaluate a variant after precomputing `B = (Xᵀ W X)⁻¹ Xᵀ W`, residuals and weights.
The covariate coefficients and adjusted genotype are each computed once and stored.
The final multiplication, square root and division each cost one arithmetic operation. -/
noncomputable def evaluateAdjustedScore {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (B : Matrix (Fin (p + 1)) (Fin n) ℝ)
    (G residual w : Fin n → ℝ) (rHat : ℝ) : ℝ × ℕ :=
  let a := Vector.ofFn (fun j => dotWithCost (B j) G)
  let g := Vector.ofFn (fun i =>
    let t := dotWithCost (X i) (fun j => (a.get j).1)
    (G i - t.1, t.2 + 1))
  let numerator := dotWithCost (fun i => (g.get i).1) residual
  let denominator := sumWithCost (fun i => (w i * (g.get i).1 * (g.get i).1, 2))
  (numerator.1 / Real.sqrt (rHat * denominator.1),
    (∑ j : Fin (p + 1), (a.get j).2) + (∑ i : Fin n, (g.get i).2) + numerator.2 + denominator.2
      + 3)

/-- **Variance-ratio adjustment for a logistic mixed-model score.** For binary phenotypes and
allele counts, the null logistic mixed model has `logit μᵢ = Xᵢ α + bᵢ`, with an intercept in
`X` and Gaussian random effects of covariance `τ Ψ`. PQL and AI-REML fitting provide the fixed
null-fit inputs below. The fitted weights, covariance, projection and adjusted genotype are
exactly the displayed `W`, `Σ`, `P` and `g` formulas.

Given the null score moments stated in the working model, the adjusted score has mean zero
and variance `r / rHat`. Consequently its variance differs from one by at most `ε` whenever
`|r / rHat - 1| ≤ ε`; this makes the page's approximation conditional on ratio-estimation
accuracy, rather than claiming an unconditional guarantee. SAIGE reuses a ratio estimated
from a small random pilot set of variants (30 in the cited paper); fitting and pilot estimation
are preprocessing, and are not asserted to produce this error bound.

The fitted inputs are held fixed when taking moments. Positivity and nonsingularity hypotheses
exclude degenerate working variances and unidentified covariates. With `p` fixed, evaluation
uses at most `(4 * (p + 1) + 9) * n` unit arithmetic operations per variant, after precomputing
`B`, residuals and weights; this is the post-fit `O(n)` claim.

Source: W. Zhou et al., *Efficiently controlling for case-control imbalance and sample relatedness
in large-scale genetic association studies*, Nature Genetics 50 (2018), 1335–1341,
https://doi.org/10.1038/s41588-018-0184-y, Online Methods, “Generalized linear mixed model for
binary traits” and “Estimate variance component and other model parameters (Step 1)”. -/
public theorem_wanted adjustedScore_null_calibration {n p : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Ω → Fin n → ℝ) (G μHat : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (Ψ : Matrix (Fin n) (Fin n) ℝ)
    (τHat rHat ε : ℝ) :
    let w := fun i => μHat i * (1 - μHat i)
    let W := diagonal w
    let Sigma := W⁻¹ + τHat • Ψ
    let P := Sigma⁻¹ - Sigma⁻¹ * X * (Xᵀ * Sigma⁻¹ * X)⁻¹ * Xᵀ * Sigma⁻¹
    let B := (Xᵀ * W * X)⁻¹ * Xᵀ * W
    let g := G - X *ᵥ (B *ᵥ G)
    let T := fun ω => g ⬝ᵥ (Y ω - μHat)
    let v := g ⬝ᵥ (P *ᵥ g)
    let vStar := g ⬝ᵥ (W *ᵥ g)
    let r := v / vStar
    let Z := fun ω => adjustedScore g (Y ω - μHat) w rHat
    ∀ (hBinary : ∀ i, ∀ᵐ ω ∂ν, Y ω i = 0 ∨ Y ω i = 1)
      (hAlleles : ∀ i, G i = 0 ∨ G i = 1 ∨ G i = 2)
      (hIntercept : ∀ i, X i 0 = 1)
      (hProb : ∀ i, 0 < μHat i ∧ μHat i < 1)
      (hτ : 0 ≤ τHat) (hΨ : Ψ.PosSemidef)
      (hRankW : IsUnit (Xᵀ * W * X).det)
      (hRankSigma : IsUnit (Xᵀ * Sigma⁻¹ * X).det)
      (hScoreLp : MemLp T 2 ν)
      (hNullMean : ∫ ω, T ω ∂ν = 0)
      (hNullVariance : ProbabilityTheory.variance T ν = v)
      (hNondegenerate : 0 < vStar) (hRatio : 0 < rHat)
      (hAccuracy : |r / rHat - 1| ≤ ε),
      (∫ ω, Z ω ∂ν = 0) ∧
      ProbabilityTheory.variance Z ν = r / rHat ∧
      |ProbabilityTheory.variance Z ν - 1| ≤ ε ∧
      (∀ ω, (evaluateAdjustedScore X B G (Y ω - μHat) w rHat).1 = Z ω) ∧
      (∀ ω, (evaluateAdjustedScore X B G (Y ω - μHat) w rHat).2 ≤
        (4 * (p + 1) + 9) * n)

end WantedExt.Biology.StatisticalGenetics.VarianceRatioAdjustedScoreWanted
