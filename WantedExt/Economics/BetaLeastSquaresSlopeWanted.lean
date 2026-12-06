/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Finance.PortfolioBeta

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Finance.PortfolioBeta

namespace WantedExt.Economics.BetaLeastSquaresSlope

/-- For square-integrable real random variables `X` and `Y` with positive variance of `Y`,
the expected squared residual `E[(X - a - bY)²]` has the unique minimizer with slope
`b₀ = assetBeta μ X Y = cov[X, Y; μ] / Var[Y; μ]` and intercept `a₀ = E[X] - b₀ E[Y]`.
Thus beta is the slope of the least-squares regression of `X` on `Y`. The probability-measure
hypothesis makes the integrals expectations, as implicit in the page's random-variable setting.

Source: ATLAS wiki, “Beta is the least-squares slope”, in
[ATLAS](https://github.com/facebookresearch/atlas-lean). The result is derived on that page
from its definitions and linked results; no external source is followed. -/
public theorem_wanted betaIsLeastSquaresSlope
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hVar : 0 < Var[Y; μ]) :
    let b₀ := assetBeta μ X Y
    let a₀ := (∫ ω, X ω ∂μ) - b₀ * (∫ ω, Y ω ∂μ)
    let L : ℝ → ℝ → ℝ := fun a b => ∫ ω, (X ω - a - b * Y ω) ^ 2 ∂μ
    ∀ a b : ℝ, L a₀ b₀ ≤ L a b ∧ (L a b = L a₀ b₀ ↔ a = a₀ ∧ b = b₀)

end WantedExt.Economics.BetaLeastSquaresSlope
