/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

/-! # Gaussian identification of the affine minimum mean-square-error estimator -/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace WantedExt.Probability.AffineMinimumMeanSquareError

open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

private abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Let `X` and `Y` be jointly Gaussian, measurable, square-integrable real random vectors on a
probability space, with positive definite observation covariance `S = Cov(Y, Y)`. The affine
predictor with slope `K = Cov(X, Y) S⁻¹` and intercept `b₀ = E[X] - K E[Y]` agrees almost everywhere
with the conditional expectation of `X` given `Y`. Its mean squared Euclidean error is therefore
no greater than that of any square-integrable measurable function of `Y`.

Source: B. D. O. Anderson and J. B. Moore, [*Optimal Filtering*][source], §5.2, Theorems 2.1–2.2
(printed pp. 93–94), nonsingular case.

[source]: https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103 -/
public theorem_wanted affineMinimumMeanSquareError {Ω : Type*} [MeasurableSpace Ω]
    {n p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec n) (Y : Ω → Vec p)
    (hX : Measurable X) (hY : Measurable Y) (hX₂ : MemLp X 2 μ) (hY₂ : MemLp Y 2 μ)
    (hYY : (crossCovariance μ Y Y).PosDef) (hGaussian : HasGaussianLaw (fun ω => (X ω, Y ω)) μ) :
    let K := slope μ X Y
    let b₀ := intercept μ X Y
    let R₀ := affineResidual X Y K b₀
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ]
      fun ω => K *ᵥ Y ω + b₀) ∧
    ∀ f : Vec p → Vec n, Measurable f → MemLp (f ∘ Y) 2 μ →
      meanSquare μ R₀ ≤ meanSquare μ (fun ω => X ω - f (Y ω))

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
