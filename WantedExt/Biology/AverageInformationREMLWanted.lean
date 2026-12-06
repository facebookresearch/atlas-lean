/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.RestrictedLikelihood.AverageInformation
public import Domains.Biology.StatisticalGenetics.MixedModel

/-! # Average-information REML -/

@[expose] public section

namespace WantedExt.Biology.AverageInformationREMLWanted

open Matrix
open MathlibExt.Probability.Statistics.LinearModel.AverageInformation

/-- For a finite-dimensional full-column-rank design and symmetric covariance components
whose linear combination is positive definite, the Gaussian restricted log likelihood has
the displayed score, observed information and expected information under `N(X b, V)`.
Its average information is a trace-free half Gram matrix and is positive semidefinite.
The likelihood omits a parameter-independent additive constant. The scoring equations give
the inverse-times-score update when average information is separately nonsingular.
With two identity components and positive sum of parameters, the covariance is positive
definite but average information has identical rows and is singular.

Source: A. R. Gilmour, R. Thompson and B. R. Cullis, "Average information REML: an efficient
algorithm for variance parameter estimation in linear mixed models", Biometrics 51 (1995),
1440–1450, https://doi.org/10.2307/2533274. -/
public theorem_wanted averageInformation_reml
    {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype r] [DecidableEq r]
    (X : Matrix n p ℝ) (A : r → Matrix n n ℝ) (σ : r → ℝ)
    (hx : Function.Injective X.mulVec) (hs : ∀ i, (A i)ᵀ = A i)
    (hv : (covarianceAt A σ).PosDef) (y : n → ℝ) (b : p → ℝ) :
    let V := covarianceAt A σ
    let P := precision X V
    let U : Matrix r n ℝ := Matrix.of fun i => A i *ᵥ (P *ᵥ y)
    let IA := average X A σ y b
    P = V⁻¹ - V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹ ∧
    logLikelihood X V y =
      -(Real.log V.det + Real.log (Xᵀ * V⁻¹ * X).det + y ⬝ᵥ P *ᵥ y) / 2 ∧
    (∀ i, score X A σ y i =
      (y ⬝ᵥ (P * A i * P) *ᵥ y - (P * A i).trace) / 2) ∧
    (∀ i j, observed X A σ y i j =
      y ⬝ᵥ (P * A i * P * A j * P) *ᵥ y - (P * A i * P * A j).trace / 2) ∧
    (∀ i j, fisher X A σ b i j = (P * A i * P * A j).trace / 2) ∧
    (∀ i j, IA i j = (observed X A σ y i j + fisher X A σ b i j) / 2 ∧
      IA i j = (y ⬝ᵥ (P * A i * P * A j * P) *ᵥ y) / 2 ∧
      IA i j = (U i ⬝ᵥ P *ᵥ U j) / 2) ∧
    IA = (1 / 2 : ℝ) • (U * P * Uᵀ) ∧
    IA.PosSemidef ∧
    (∀ (hn : IsUnit IA.det) (next : r → ℝ),
      IA *ᵥ (next - σ) = score X A σ y ↔
        next = σ + IA⁻¹ *ᵥ score X A σ y) ∧
    (∀ τ : Fin 2 → ℝ, 0 < τ 0 + τ 1 →
      let B : Fin 2 → Matrix n n ℝ := fun _ => 1
      let Q := precision X (covarianceAt B τ)
      let J := average X B τ y b
      (covarianceAt B τ).PosDef ∧
      B 0 *ᵥ (Q *ᵥ y) = B 1 *ᵥ (Q *ᵥ y) ∧
      (∀ k, J 0 k = J 1 k) ∧ J.det = 0)

end WantedExt.Biology.AverageInformationREMLWanted
