/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace WantedExt.Biology.ConditionalGrangerWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- First difference `Δ = 1 - L`, where `L S t = S (t - 1)`, coordinatewise. -/
def difference {Ω ι : Type*} (S : ℤ → ι → Ω → ℝ) : ℤ → ι → Ω → ℝ :=
  fun t i ω => S t i ω - S (t - 1) i ω

/-- The `k`-th difference `Δ^k = (1 - L)^k` of a vector-valued time series: the first
difference applied `k` times; `k = 0` retains the series. -/
def kthDifference {Ω ι : Type*} (k : ℕ) (S : ℤ → ι → Ω → ℝ) : ℤ → ι → Ω → ℝ :=
  difference^[k] S

/-- Regressors at the strictly past times `t - 1, ..., t - p`. -/
def pastRegressors {Ω ι : Type*} (S : ℤ → ι → Ω → ℝ) (p : ℕ) (t : ℤ) :
    (Fin p × ι) → Ω → ℝ :=
  fun a => S (t - (a.1.val : ℤ) - 1) a.2

/-- An affine linear predictor with intercept `b.1` and regressor coefficients `b.2`. -/
noncomputable def linearPredictor {Ω J : Type*} [Fintype J]
    (W : J → Ω → ℝ) (b : ℝ × (J → ℝ)) : Ω → ℝ :=
  fun ω => b.1 + ∑ j, b.2 j * W j ω

/-- Coordinatewise population least squares over all intercepts and regressor coefficients.
For square-integrable responses and regressors this is their affine linear projection. -/
def IsLeastSquaresFit {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (U : ι → Ω → ℝ) (W : J → Ω → ℝ)
    (b : ι → ℝ × (J → ℝ)) : Prop :=
  ∀ (i : ι) (c : ℝ × (J → ℝ)),
    (∫ ω, (U i ω - linearPredictor W (b i) ω) ^ 2 ∂μ) ≤
      ∫ ω, (U i ω - linearPredictor W c ω) ^ 2 ∂μ

/-- Conditional Granger causality: the natural logarithm of the determinant ratio of
restricted and full prediction-error covariance matrices. The statistical interpretation
requires nonsingular covariances; real logarithm and division are totalized otherwise. -/
noncomputable def conditionalGranger {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (ε₁ ε₃ : ι → Ω → ℝ) : ℝ :=
  Real.log
    ((Matrix.det fun i j => covariance (ε₁ i) (ε₁ j) μ) /
      (Matrix.det fun i j => covariance (ε₃ i) (ε₃ j) μ))

/-- **Conditional Granger causality of differenced series, in the time domain.**
Fit the `X` equation of the joint VARs `(Δ^k X, Δ^k Z)` and
`(Δ^k X, Δ^k Y, Δ^k Z)` by population least squares using the same `p` past lags.
The other response equations are separable and do not affect these fits. The intercepts
account for means. Assume finite coordinate sets, square integrability of the differenced
series, and positive definite full-model error covariance `Σ₃`. These are the finite-order,
finite-variance, nonsingular conditions for the source's log-determinant formula.

Both population fits exist under these moment conditions. For any choices of fitted
coefficients, `F = log (det Σ₁ / det Σ₃)` is nonnegative: nesting gives positive semidefinite
`Σ₁ - Σ₃`. It is zero exactly when adding the past of `Y` leaves the optimal prediction
of every `X` coordinate unchanged almost surely. In particular, it is zero if all
past-`Y` coefficients in the full `X` equation vanish. This is the source's entirely
`Z`-mediated case, interpreted as a sufficient linear-prediction condition. No uniqueness
of coefficients is required. For a single `X` coordinate the formula is the logarithm
of the ratio of residual variances.

The statement applies at each time, hence also to stationary `k`-th differences of
ARIMA series; the nested-projection property requires only the stated moment conditions.

Source: C. Zou, C. Ladroue, S. Guo and J. Feng, "Identifying interactions in the time and
frequency domains in local and global networks - A Granger Causality Approach",
BMC Bioinformatics 11, 337 (2010), Methods, conditional Granger causality in the time
domain, Eqs. (1)-(6), https://doi.org/10.1186/1471-2105-11-337. -/
public theorem_wanted conditional_granger_properties
    {Ω ιX ιY ιZ : Type*} [MeasurableSpace Ω]
    [Fintype ιX] [DecidableEq ιX] [Nonempty ιX] [Fintype ιY] [Fintype ιZ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℤ → ιX → Ω → ℝ) (Y : ℤ → ιY → Ω → ℝ) (Z : ℤ → ιZ → Ω → ℝ)
    (k p : ℕ) (t : ℤ)
    (hX : ∀ (s : ℤ) (i : ιX), MemLp (kthDifference k X s i) 2 μ)
    (hY : ∀ (s : ℤ) (i : ιY), MemLp (kthDifference k Y s i) 2 μ)
    (hZ : ∀ (s : ℤ) (i : ιZ), MemLp (kthDifference k Z s i) 2 μ) :
    let dX := kthDifference k X
    let dY := kthDifference k Y
    let dZ := kthDifference k Z
    let W₁ := pastRegressors (fun s => Sum.elim (dX s) (dZ s)) p t
    let W₃ := pastRegressors (fun s => Sum.elim (dX s) (Sum.elim (dY s) (dZ s))) p t
    (∃ (b₁ : ιX → ℝ × ((Fin p × (ιX ⊕ ιZ)) → ℝ))
      (b₃ : ιX → ℝ × ((Fin p × (ιX ⊕ (ιY ⊕ ιZ))) → ℝ)),
      IsLeastSquaresFit μ (dX t) W₁ b₁ ∧ IsLeastSquaresFit μ (dX t) W₃ b₃) ∧
    ∀ (b₁ : ιX → ℝ × ((Fin p × (ιX ⊕ ιZ)) → ℝ))
      (b₃ : ιX → ℝ × ((Fin p × (ιX ⊕ (ιY ⊕ ιZ))) → ℝ))
      (hfit₁ : IsLeastSquaresFit μ (dX t) W₁ b₁)
      (hfit₃ : IsLeastSquaresFit μ (dX t) W₃ b₃),
    let P₁ := fun i => linearPredictor W₁ (b₁ i)
    let P₃ := fun i => linearPredictor W₃ (b₃ i)
    let ε₁ := fun i ω => dX t i ω - P₁ i ω
    let ε₃ := fun i ω => dX t i ω - P₃ i ω
    let Sigma₁ : Matrix ιX ιX ℝ := fun i j => covariance (ε₁ i) (ε₁ j) μ
    let Sigma₃ : Matrix ιX ιX ℝ := fun i j => covariance (ε₃ i) (ε₃ j) μ
    ∀ (hSigma₃ : Sigma₃.PosDef),
    let F := conditionalGranger μ ε₁ ε₃
    (Sigma₁ - Sigma₃).PosSemidef ∧
    0 ≤ F ∧
    (F = 0 ↔ ∀ i : ιX, P₁ i =ᵐ[μ] P₃ i) ∧
    ((∀ (i : ιX) (l : Fin p) (j : ιY), (b₃ i).2 (l, Sum.inr (Sum.inl j)) = 0) →
      F = 0) ∧
    (∀ i : ιX, (∀ j : ιX, j = i) →
      F = Real.log (variance (ε₁ i) μ / variance (ε₃ i) μ))

end WantedExt.Biology.ConditionalGrangerWanted
