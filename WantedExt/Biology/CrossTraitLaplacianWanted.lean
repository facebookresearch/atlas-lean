/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Regression.LeastSquares
public import MathlibExt.Probability.Statistics.GaussianGraphicalModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Domains.Biology.StatisticalGenetics.CrossTraitLaplacian

@[expose] public section

namespace WantedExt.Biology.CrossTraitLaplacianWanted

open Matrix MeasureTheory ProbabilityTheory Filter
open Cslib.MachineLearning.LeastSquares
open MathlibExt.Probability.Statistics.GaussianGraphicalModel
open scoped BigOperators Topology NNReal

/-- The Gaussian sampling model before observing responses: for every trait `k` and individual
`i`, almost surely `Y k i = d.intercept k + ∑ j, d.design k i j * trueEffect k j + ε k i`,
where each error `ε k i` is measurable with law `N(0, σ_k²)` and, within each trait, the
errors are mutually independent. No independence between traits is imposed. -/
def IsGaussianModel {K P M : ℕ} (d : Data K P M) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y ε : (k : Fin K) → Fin (d.n k) → Ω → ℝ)
    (trueEffect : Fin K → Fin P → ℝ) (σ : Fin K → ℝ≥0) : Prop :=
  (∀ k i, Measurable (ε k i) ∧ μ.map (ε k i) = gaussianReal 0 (σ k ^ 2)) ∧
  (∀ k, iIndepFun (ε k) μ) ∧
  ∀ k i, ∀ᵐ ω ∂μ,
    Y k i ω = d.intercept k + (∑ j, d.design k i j * trueEffect k j) + ε k i ω

/-- For a symmetric real matrix `W` (`Wᵀ = W`) and every vector `z`, the weighted Laplacian
energy `zᵀ (diag(W 1) - W) z` equals `(∑ i, ∑ j, W i j * (z i - z j) ^ 2) / 2`. -/
theorem laplacianEnergy_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : Wᵀ = W) (z : ι → ℝ) :
    laplacianEnergy W z = (∑ i, ∑ j, W i j * (z i - z j) ^ 2) / 2 :=
  (dotProduct_laplacian_mulVec_and_posDef_leroux hW).1 z

/-- Convexity on all of `ℝ^P` of the normalized single-trait Lasso objective `traitObjective d
.lasso lam1 k` (the trait's residual sum of squares divided by `2 n_k`, plus `lam1` times
the sum of absolute coefficients), for `lam1 ≥ 0`. -/
theorem convexOn_traitLasso {K P M : ℕ} (d : Data K P M) (lam1 : ℝ)
    (hlam1 : 0 ≤ lam1) (k : Fin K) :
    ConvexOn ℝ Set.univ (traitObjective d .lasso lam1 k) := by
  change ConvexOn ℝ Set.univ (fun β =>
    lasso (d.design k) (fun i => d.response k i - d.intercept k)
      (2 * (d.n k : ℝ) * lam1) β / (2 * (d.n k : ℝ)))
  have hn : 0 < (d.n k : ℝ) := by exact_mod_cast d.sampleSize_pos k
  have h := convexOn_lasso (d.design k)
    (fun i => d.response k i - d.intercept k)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn.le) hlam1)
  simpa [div_eq_mul_inv, mul_comm] using
    h.smul (inv_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn.le))

end WantedExt.Biology.CrossTraitLaplacianWanted
