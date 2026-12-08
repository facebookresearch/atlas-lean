/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.LinearModel.FittedProjection

/-!
# Decomposition of the total sum of squares

For a design whose column space contains the constant vector, the centered total sum of
squares splits into explained and residual sums of squares, and the coefficient of
determination lies in `[0, 1]` when the response is not constant.
-/

open scoped BigOperators

open MathlibExt.Probability.FiniteProbability WithLp

namespace WantedExt.Probability.TotalSumSquaresDecomposition

/-- **Decomposition of the total sum of squares.** Let `X` be a real design matrix on a
nonempty finite sample (`Nonempty m` encodes `n ≥ 1`) whose column space contains the
constant-one vector, let `f` be the orthogonal projection of `y` onto that space, let
`μ` be the sample mean and `e = y - f` the residual. Then the centered total sum of
squares splits as `∑ (y - μ)^2 = ∑ (f - μ)^2 + ∑ e^2`, since `f - μ 1` lies in the column
space and `e` is orthogonal to it; no full-rank hypothesis is needed. By
`MathlibExt.Probability.Statistics.LinearModel.least_squares_fitted_projection`, `f` is
the least-squares fitted vector of every minimizer. If `y` is not constant, the total sum
is positive and the coefficient of determination `1 - ∑ e^2 / ∑ (y - μ)^2` lies in
`[0, 1]`. Without the constant vector the identity can fail (see the source for the
classical sums of squares; the page's two-point necessity example is context, not
formalized here).

Source: G. Rodríguez, *Generalized Linear Models*, chapter 2 "Linear models for continuous
data", §2.4.4 (coefficient of determination), https://grodri.github.io/glms/notes/c2.pdf. -/
public theorem_wanted totalSumSquaresDecomposition {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (hOne : toLp 2 (fun _ : m => (1 : ℝ)) ∈ X.toEuclideanLin.range) :
    let f := X.toEuclideanLin.range.starProjection y
    let μ := sampleMean (fun i => y i)
    let tss := ∑ i, (y i - μ) ^ 2
    let ess := ∑ i, (f i - μ) ^ 2
    let rss := ∑ i, (y i - f i) ^ 2
    (tss = ess + rss) ∧
      ((¬ ∃ c : ℝ, ∀ i, y i = c) → 0 < tss ∧ 1 - rss / tss ∈ Set.Icc (0 : ℝ) 1)

end WantedExt.Probability.TotalSumSquaresDecomposition
