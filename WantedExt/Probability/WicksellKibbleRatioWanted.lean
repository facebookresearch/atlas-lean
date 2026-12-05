/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.WicksellKibble
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Ratio law for the Wicksell–Kibble bivariate gamma distribution -/

open MeasureTheory Set

namespace ProbabilityTheory.WicksellKibble

/-- For common shape `α > 0`, rates `p, q > 0` and correlation `0 < ρ < 1`, if `(M,U)`
has Lebesgue density `jointPDF α p q ρ`, then `M / (M + U)` has Lebesgue density
`ratioPDFReal α (p / q) ρ`. The rate ratio `p / q` is the second marginal mean divided by
the first. This is Proposition 1 of Weinhold et al. (2016), Eq. (9), in the parametrization
of Eq. (10), https://doi.org/10.1186/s12859-016-1347-4. -/
public theorem_wanted map_ratio_eq_withDensity {α p q ρ : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hq : 0 < q) (hρ : ρ ∈ Ioo 0 1) :
    Measure.map (fun x : ℝ × ℝ ↦ x.1 / (x.1 + x.2))
        ((volume : Measure (ℝ × ℝ)).withDensity (jointPDF α p q ρ)) =
      volume.withDensity (fun b ↦ ENNReal.ofReal (ratioPDFReal α (p / q) ρ b))

end ProbabilityTheory.WicksellKibble
