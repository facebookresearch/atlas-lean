/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ProximalContamination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance

import Batteries.Data.Vector.Lemmas

/-!
# Variance-ratio adjusted score test in a logistic mixed model

For fixed null-fit inputs of a logistic mixed model with $n$ individuals (fitted means
$\hat\mu$, working weights $w_i = \hat\mu_i (1 - \hat\mu_i)$ with $W = \operatorname{diag}(w)$,
working covariance $\Sigma = W^{-1} + \hat\tau \Psi$, its projection $P$ and the covariate-adjusted
genotype $g$) and a variance-ratio estimate $\hat r$, `adjustedScore` divides the score
$g^\top (Y - \hat\mu)$ by $\sqrt{\hat r\, g^\top W g}$. For any weights $w$ with $W$ positive
definite, $\hat r > 0$ and $g^\top W g > 0$, `adjustedScore_sq_eq_mmChiSq` writes its square as the
mixed-model chi-squared statistic divided by $\hat r$. For $n \ge 1$, $\hat r > 0$ and
$g^\top W g > 0$, `adjustedScore_null_calibration` states that, given the null score moments (mean
zero and variance $g^\top P g$), the adjusted score has mean zero and variance $r / \hat r$ with
$r = g^\top P g / g^\top W g$, so that its variance differs from one by at most $\varepsilon$ when
$|r / \hat r - 1| \le \varepsilon$; and that `evaluateAdjustedScore` returns it with at most
$(4 (p + 1) + 9)\, n$ unit arithmetic operations, counted by `sumWithCost` and `dotWithCost`.

## Implementation notes

The cost of `sumWithCost` is the sum of the summands' costs plus one addition per summand, which
gives the operation count of `evaluateAdjustedScore`.
-/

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

/-- Folding pairs by adding values and costs, with one addition per element. -/
private theorem foldl_cost (l : List (ℝ × ℕ)) (a : ℝ × ℕ) :
    l.foldl (fun a b => (a.1 + b.1, a.2 + b.2 + 1)) a =
      (a.1 + (l.map Prod.fst).sum, a.2 + (l.map Prod.snd).sum + l.length) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    ext <;> simp <;> ring

/-- The value of `sumWithCost` is the sum of the values, and its cost the sum of the costs plus
one per summand. -/
private theorem sumWithCost_eq {m : ℕ} (f : Fin m → ℝ × ℕ) :
    sumWithCost f = (∑ i, (f i).1, (∑ i, (f i).2) + m) := by
  unfold sumWithCost
  rw [foldl_cost]
  simp [List.sum_ofFn]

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
The proof does not use that the moments are taken under a probability measure, that the
phenotypes are binary, that the genotypes are allele counts, that the covariates include an
intercept, that the fitted means lie strictly between zero and one, that the random-effect
covariance is a nonnegative multiple of a positive semidefinite matrix, the two nonsingularity
hypotheses or that the score is square-integrable; the statement keeps them as part of the model.

Source: W. Zhou et al., *Efficiently controlling for case-control imbalance and sample relatedness
in large-scale genetic association studies*, Nature Genetics 50 (2018), 1335–1341,
https://doi.org/10.1038/s41588-018-0184-y, Online Methods, “Generalized linear mixed model for
binary traits” and “Estimate variance component and other model parameters (Step 1)”. -/
public theorem adjustedScore_null_calibration {n p : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [_hν : IsProbabilityMeasure ν]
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
    ∀ (_hBinary : ∀ i, ∀ᵐ ω ∂ν, Y ω i = 0 ∨ Y ω i = 1)
      (_hAlleles : ∀ i, G i = 0 ∨ G i = 1 ∨ G i = 2)
      (_hIntercept : ∀ i, X i 0 = 1)
      (_hProb : ∀ i, 0 < μHat i ∧ μHat i < 1)
      (_hτ : 0 ≤ τHat) (_hΨ : Ψ.PosSemidef)
      (_hRankW : IsUnit (Xᵀ * W * X).det)
      (_hRankSigma : IsUnit (Xᵀ * Sigma⁻¹ * X).det)
      (_hScoreLp : MemLp T 2 ν)
      (_hNullMean : ∫ ω, T ω ∂ν = 0)
      (_hNullVariance : ProbabilityTheory.variance T ν = v)
      (_hNondegenerate : 0 < vStar) (_hRatio : 0 < rHat)
      (_hAccuracy : |r / rHat - 1| ≤ ε),
      (∫ ω, Z ω ∂ν = 0) ∧
      ProbabilityTheory.variance Z ν = r / rHat ∧
      |ProbabilityTheory.variance Z ν - 1| ≤ ε ∧
      (∀ ω, (evaluateAdjustedScore X B G (Y ω - μHat) w rHat).1 = Z ω) ∧
      (∀ ω, (evaluateAdjustedScore X B G (Y ω - μHat) w rHat).2 ≤
        (4 * (p + 1) + 9) * n) := by
  -- Every named hypothesis after the `let`s carries a leading underscore: no later part of the
  -- type mentions it, and the unused-variables linter flags such a name whether or not the proof
  -- uses the hypothesis.
  intro w W Sigma P B g T v vStar r Z _ _ _ _ _ _ _ _ _ hNullMean hNullVariance hNondegenerate
    hRatio hAccuracy
  have hc : 0 < rHat * vStar := mul_pos hRatio hNondegenerate
  have hZ : Z = fun ω => (Real.sqrt (rHat * vStar))⁻¹ * T ω := by
    funext ω
    simp only [Z, adjustedScore, T, vStar, W]
    rw [div_eq_inv_mul]
  have hvar : ProbabilityTheory.variance Z ν = r / rHat := by
    rw [hZ, ProbabilityTheory.variance_const_mul, hNullVariance, inv_pow,
      Real.sq_sqrt hc.le]
    simp only [r]
    field_simp
  have hgi : ∀ i, (G i - ∑ j, X i j * ∑ k, B j k * G k) = g i := fun i => by
    simp only [g, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have heval : ∀ ω, (evaluateAdjustedScore X B G (Y ω - μHat) w rHat).1 = Z ω := by
    intro ω
    simp only [evaluateAdjustedScore, dotWithCost, sumWithCost_eq, Vector.get_ofFn, hgi]
    simp only [Z, adjustedScore, dotProduct, Matrix.mulVec_diagonal]
    congr 3
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, hvar, ?_, heval, ?_⟩
  · rw [hZ, integral_const_mul, hNullMean, mul_zero]
  · rw [hvar]; exact hAccuracy
  · intro ω
    simp only [evaluateAdjustedScore, dotWithCost, sumWithCost_eq, Vector.get_ofFn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    nlinarith

end WantedExt.Biology.StatisticalGenetics.VarianceRatioAdjustedScoreWanted
