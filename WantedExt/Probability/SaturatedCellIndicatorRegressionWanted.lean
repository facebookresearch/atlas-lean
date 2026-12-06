/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.LinearModel.FittedProjection

open scoped BigOperators

namespace WantedExt.Probability.SaturatedCellIndicatorRegression

/-- For finite observations assigned to finitely many cells and real responses, regression
on all cell indicators without an intercept has a least-squares minimizer. Every minimizer's
coefficient for a nonempty cell is its sample mean, and each observation's fitted value is
the mean of its cell. An empty cell has a zero indicator column, and every real value occurs
as its coefficient in some minimizer, so that coefficient is not identified. The assignment
need not be surjective. Minimality uses the Euclidean residual norm, as in the fitted-projection
prerequisite; it has the same minimizers as the squared norm.

Source: ATLAS, [*A saturated cell-indicator regression reproduces cell means*][source],
derived there from the cell-indicator definitions and the fitted-projection result.

[source]: https://github.com/facebookresearch/atlas-lean/blob/3730807518511d988db8fcc8af4fc7c7e345b3f5/blueprint/roadmap/Probability/linear-models-multivariate/ordinary-least-squares/saturated-cell-regression-reproduces-cell-means.md -/
public theorem_wanted saturatedCellIndicatorRegression {I C : Type*}
    [Fintype I] [Fintype C] [DecidableEq C] (cell : I → C) (y : EuclideanSpace ℝ I) :
    let X : Matrix I C ℝ := fun i c => if cell i = c then 1 else 0
    let A := X.toEuclideanLin
    let members := fun c : C => Finset.univ.filter (fun i : I => cell i = c)
    let mean := fun c : C => (∑ i ∈ members c, y i) / ((members c).card : ℝ)
    let minimizes := fun β : EuclideanSpace ℝ C =>
      ∀ γ : EuclideanSpace ℝ C, ‖y - A β‖ ≤ ‖y - A γ‖
    (∃ β : EuclideanSpace ℝ C, minimizes β) ∧
      (∀ β : EuclideanSpace ℝ C, minimizes β →
        (∀ c : C, (members c).Nonempty → β c = mean c) ∧
          ∀ i : I, (A β) i = mean (cell i)) ∧
      (∀ c : C, members c = ∅ →
        (∀ i : I, X i c = 0) ∧
          ∀ a : ℝ, ∃ β : EuclideanSpace ℝ C, minimizes β ∧ β c = a)

end WantedExt.Probability.SaturatedCellIndicatorRegression
