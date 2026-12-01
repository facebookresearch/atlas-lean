/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Statistics.CovarianceMatrix

/-!
# Affine minimum mean-square-error estimation

The squared Euclidean loss is written as the sum of coordinate squares. For a general affine
predictor its error second moment need not be its error covariance. They agree at the optimum,
where the error has mean zero.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace WantedExt.Probability.AffineMinimumMeanSquareError

private abbrev Vec (n : ℕ) := Fin n → ℝ

private noncomputable def mean {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (X : Ω → Vec n) : Vec n := fun i => ∫ ω, X ω i ∂μ

private noncomputable def selfCovariance {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (X : Ω → Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  MathlibExt.Probability.Finance.PortfolioVariance.covMatrix μ (fun i ω => X ω i)

private noncomputable def crossCovariance {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (μ : Measure Ω) (X : Ω → Vec n) (Y : Ω → Vec p) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j => covariance (fun ω => X ω i) (fun ω => Y ω j) μ

private noncomputable def secondMoment {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (R : Ω → Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, R ω i * R ω j ∂μ

private noncomputable def meanSquare {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (R : Ω → Vec n) : ℝ :=
  ∫ ω, ∑ i, (R ω i) ^ 2 ∂μ

private def outerSquare {n : ℕ} (v : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v i * v j

private def residual {Ω : Type*} {n p : ℕ} (X : Ω → Vec n) (Y : Ω → Vec p)
    (A : Matrix (Fin n) (Fin p) ℝ) (b : Vec n) : Ω → Vec n :=
  fun ω => X ω - (A *ᵥ Y ω + b)

/-- For square-integrable real random vectors `X` and `Y` with positive definite covariance
`covYY`, the predictor with slope `K = covXY * covYY⁻¹` and intercept `mean X - K *ᵥ mean Y`
uniquely minimizes the mean squared Euclidean error among affine predictors. The error second
moment differs from its optimum by `(A - K) * covYY * (A - K)ᵀ` and the outer product of the
mean error with itself. The corresponding trace identity gives the squared loss, while the
matrix identity gives minimality in positive semidefinite order. The optimal error has zero
mean and zero cross covariance with `Y`. For a jointly Gaussian pair the optimum agrees
almost everywhere with the conditional expectation of `X` given `Y`, and is also optimal
among square-integrable predictors measurable as functions of `Y`.

Source: B. D. O. Anderson and J. B. Moore, [*Optimal Filtering*][source], §5.2, Theorems 2.1–2.3
and 2.5 (printed pp. 93–95). Only the nonsingular case is stated here.

[source]: https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103 -/
public theorem_wanted affineMinimumMeanSquareError {Ω : Type*} [MeasurableSpace Ω]
    {n p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec n) (Y : Ω → Vec p)
    (hX : Measurable X) (hY : Measurable Y) (hX₂ : MemLp X 2 μ) (hY₂ : MemLp Y 2 μ)
    (hYY : (selfCovariance μ Y).PosDef) :
    let covYY := selfCovariance μ Y
    let covXY := crossCovariance μ X Y
    let K := covXY * covYY⁻¹
    let b₀ := mean μ X - K *ᵥ mean μ Y
    let R₀ := residual X Y K b₀
    let C := selfCovariance μ X - K * covXY.transpose
    (∀ A : Matrix (Fin n) (Fin p) ℝ, ∀ b : Vec n,
      let bias := mean μ X - (A *ᵥ mean μ Y + b)
      let excess := (A - K) * covYY * (A - K).transpose
      let R := residual X Y A b
      secondMoment μ R = C + excess + outerSquare bias ∧
        meanSquare μ R = C.trace + excess.trace + ∑ i, (bias i) ^ 2) ∧
    (∀ A : Matrix (Fin n) (Fin p) ℝ, ∀ b : Vec n,
      let R := residual X Y A b
      meanSquare μ R₀ ≤ meanSquare μ R ∧
        (meanSquare μ R = meanSquare μ R₀ ↔ A = K ∧ b = b₀) ∧
        (secondMoment μ R - secondMoment μ R₀).PosSemidef) ∧
    mean μ R₀ = 0 ∧ crossCovariance μ R₀ Y = 0 ∧
    (HasGaussianLaw (fun ω => (X ω, Y ω)) μ →
      (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ]
        fun ω => K *ᵥ Y ω + b₀) ∧
      ∀ f : Vec p → Vec n, Measurable f → MemLp (f ∘ Y) 2 μ →
        meanSquare μ R₀ ≤ meanSquare μ (fun ω => X ω - f (Y ω)))

/-- With standard normal observation `Y` and target `X = Y²`, the best scalar affine predictor
is the constant `1`, whereas the conditional mean given `Y` is `Y²`. The displayed quadratic
risk identity makes the affine minimizer unique. This illustrates the need for the joint
Gaussian hypothesis in `affineMinimumMeanSquareError`. -/
public theorem_wanted gaussianSquareAffineCounterexample :
    let μ := gaussianReal 0 1
    let Y : ℝ → ℝ := id
    let X : ℝ → ℝ := fun y => y ^ 2
    (∀ a b : ℝ, (∫ y, (X y - (a * Y y + b)) ^ 2 ∂μ) = 2 + a ^ 2 + (b - 1) ^ 2) ∧
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ] X) ∧
    ¬ (X =ᵐ[μ] fun _ => (1 : ℝ))

end WantedExt.Probability.AffineMinimumMeanSquareError
