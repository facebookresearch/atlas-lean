/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.PaleyZygmund

public section

open MeasureTheory

namespace ProbabilityTheory

noncomputable def mendelsonSmallBallFunction {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P : Measure 𝓧) (𝓕 : Set (Lp ℝ 2 P)) (u : ℝ) : ENNReal :=
  ⨅ h ∈ {h | h ≠ 0 ∧ ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, h = f - g}, P {x | u * ‖h‖ ≤ |h x|}

/-- **Mendelson's small-ball condition.** On a probability space `(𝓧, P)`, for `κ > 0`
and `0 < η ≤ 1`, the `(κ, η)`-small-ball condition is the predicate `C` on classes
`𝓕 ⊆ L²(P)` defined by
`C 𝓕 ↔ ∀ f, g ∈ 𝓕, P(|f(X) - g(X)| ≥ κ ‖f - g‖₂) ≥ η`,
equivalently `ENNReal.ofReal η ≤ mendelsonSmallBallFunction P 𝓕 κ` where
`mendelsonSmallBallFunction P 𝓕 u = ⨅ h ∈ (𝓕 - 𝓕) \ {0}, P(|h(X)| ≥ u ‖h‖₂)`
is the uniform small-ball function of the difference class `𝓗 = 𝓕 - 𝓕`.
The constants are uniform over the difference class, and no boundedness or upper-tail
assumption is imposed. Here `Lp ℝ 2 P` consists of square-integrable real functions modulo
almost-everywhere equality; pointwise values use Mathlib's strongly measurable representatives.

Sources: S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015),
Article 21, Assumption 3.1 and Section 4, https://doi.org/10.1145/2699439;
V. Koltchinskii and S. Mendelson, *Bounding the smallest singular value of a random matrix
without concentration*, International Mathematics Research Notices 2015(23) (2015),
Section 2, https://doi.org/10.1093/imrn/rnv096. -/
def_wanted mendelsonSmallBallCondition {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P : Measure 𝓧) [IsProbabilityMeasure P] (κ η : ℝ)
    (hκ : 0 < κ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    {C : Set (Lp ℝ 2 P) → Prop //
      ∀ 𝓕, (C 𝓕 ↔ ∀ f ∈ 𝓕, ∀ g ∈ 𝓕,
        η ≤ P.real {x | κ * ‖f - g‖ ≤ |f x - g x|}) ∧
        ((∀ f ∈ 𝓕, ∀ g ∈ 𝓕, η ≤ P.real {x | κ * ‖f - g‖ ≤ |f x - g x|}) ↔
          ENNReal.ofReal η ≤ mendelsonSmallBallFunction P 𝓕 κ)}

end ProbabilityTheory
