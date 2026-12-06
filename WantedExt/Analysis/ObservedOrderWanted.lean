/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MathlibExt.Analysis.Numerical

/-- **Observed order of accuracy on three grids.** For positive spacings
`h₁ < h₂ < h₃` with common refinement ratio `r = h₂ / h₁ = h₃ / h₂ > 1`,
and corresponding real outputs `f₁`, `f₂`, `f₃`, let
`ρ = (f₃ - f₂) / (f₂ - f₁)`. The observed order is defined exactly when
`f₂ ≠ f₁` and `ρ > 0`, and then equals `Real.log ρ / Real.log r`.
Otherwise there is no observed order, including a zero numerator, a zero
denominator, or oscillatory differences.

Positive `ρ` means precisely that the successive differences have the same
nonzero sign. A defined order is positive exactly when `ρ > 1`, or equivalently
when the difference magnitudes shrink toward the finest grid. For `0 < ρ ≤ 1`
the order is nonpositive and the differences do not shrink. Positive spacings
are explicit, as in the sources' grid-refinement setting.

These are diagnostics of the three samples. They do not establish a limit as
spacing tends to zero. Recovery of a true positive power-law exponent requires
the separate power-law error assumptions; comparison with the formal truncation
error order is evidence about whether the grids are in the asymptotic range.

Sources: J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn Research
Center, NPARC tutorial (10 February 2021), "Order of Grid Convergence",
<https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>;
W. L. Oberkampf and T. G. Trucano, *Verification and Validation in Computational
Fluid Dynamics*, SAND2002-0529 (March 2002), §3.3.3, equation (11),
<https://www.osti.gov/servlets/purl/793406>;
ITTC, *Uncertainty Analysis in CFD Verification and Validation, Methodology and
Procedures*, 7.5-03-01-01, Revision 04 (2021), §§4.1–4.2,
<https://www.ittc.info/media/9765/75-03-01-01.pdf>. -/
def_wanted observedOrder
    (h₁ h₂ h₃ r f₁ f₂ f₃ : ℝ)
    (h₁pos : 0 < h₁) (h₁₂ : h₁ < h₂) (h₂₃ : h₂ < h₃)
    (hr₁₂ : r = h₂ / h₁) (hr₂₃ : r = h₃ / h₂) (hr : 1 < r) :
    let ρ : ℝ := (f₃ - f₂) / (f₂ - f₁)
    {order : Option ℝ //
      (∀ p : ℝ, order = some p ↔
        f₂ ≠ f₁ ∧ 0 < ρ ∧ p = Real.log ρ / Real.log r) ∧
      (order = none ↔ f₂ = f₁ ∨ ρ ≤ 0) ∧
      (0 < ρ ↔
        (0 < f₂ - f₁ ∧ 0 < f₃ - f₂) ∨
          (f₂ - f₁ < 0 ∧ f₃ - f₂ < 0)) ∧
      (∀ p : ℝ, order = some p →
        (0 < p ↔ 1 < ρ) ∧
        (0 < p ↔ |f₂ - f₁| < |f₃ - f₂|) ∧
        (p ≤ 0 ↔ ρ ≤ 1) ∧
        (p ≤ 0 ↔ |f₃ - f₂| ≤ |f₂ - f₁|))}

end MathlibExt.Analysis.Numerical
