/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.PortfolioBeta
public import Mathlib.Order.Filter.Extr

import MathlibExt.Probability.Statistics.LinearModel.PopulationLeastSquares

/-!
# Beta is the least-squares slope

For square-integrable real asset and market returns on a probability space with positive
market variance, the beta of the asset return relative to the market return is the unique
slope that minimizes expected squared error when fitting a free intercept and slope.

## References

* ATLAS roadmap, *Beta is the least-squares slope*, statement and proof paragraphs, and its
  linked definition *Beta of a return relative to the market return*. No external source is
  followed.
-/

public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.Finance.PortfolioBeta

/-- **Beta is the least-squares slope.** Let the real asset return `X` and real market return `Y`
be square-integrable under a probability measure `μ`, and suppose `Var[Y; μ] > 0`. Among all real
intercept–slope pairs `(a, b)`, the expected squared residual `∫ ω, (X ω - a - b * Y ω) ^ 2 ∂μ`
is minimized exactly when `b = assetBeta μ X Y` and `a = μ[X] - b * μ[Y]`. The beta uses the
market variance in the denominator, which is nonzero here. See the statement of *Beta is the
least-squares slope* in the ATLAS roadmap. -/
theorem isMinOn_least_squares_iff_assetBeta
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVar : 0 < Var[Y; μ]) (a b : ℝ) :
    IsMinOn (fun p : ℝ × ℝ ↦ ∫ ω, (X ω - p.1 - p.2 * Y ω) ^ 2 ∂μ) Set.univ (a, b) ↔
      b = assetBeta μ X Y ∧ a = μ[X] - b * μ[Y] := by
  simpa only [assetBeta] using
    Statistics.LinearModel.isMinOn_population_least_squares_iff hX hY hVar a b

end MathlibExt.Probability.Finance.PortfolioBeta
