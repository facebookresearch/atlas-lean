/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.FinalSizeDistributedResistance

/-!
# The four clauses of the final size curve

The page's statements for the model of
`Domains.Biology.Epidemiology.FinalSizeDistributedResistance`: the behaviour of the final
cumulative force of infection at a small initial dose, the smooth branch where the slope of
the force response stays below one, the jump where it exceeds one somewhere, and the shape
of the curve under monotonicity or compact support of the resistance density.

The borderline case where the slope of the force response reaches but never exceeds one is
left open by the source, so no statement covers it.

## References

* Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double
  threshold phenomenon (and a possible application to Covid-19)", *Journal of Mathematical
  Biology* 92 (2026), 33, <https://doi.org/10.1007/s00285-026-02348-8>; numbering as in
  arXiv:2409.17278, Section 5.
-/

open Filter MeasureTheory Set
open scoped Topology

open WantedExt.Biology.KermackMcKendrickDoseThresholdWanted (IsDistributedResistance)
open Domains.Biology.Epidemiology.FinalSizeDistributedResistance

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FinalSizeDistributedResistanceWanted

/-- **The derivative of the force response.** `F` is differentiable on the nonnegative
half-line with derivative `forceResponseDeriv`, it increases there, and it tends to the
basic reproduction number at infinity.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5 (numbering as in
arXiv:2409.17278): the properties of `F` preceding the final size statement. -/
theorem_wanted hasDerivAt_forceResponse {R : ℝ} (hR : 0 < R) {ν : Measure ℝ} {σ : ℝ → ℝ}
    (hσ : IsDistributedResistance ν σ) :
    (∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt (forceResponse R σ) (forceResponseDeriv R σ y)
        (Ici 0) y) ∧
      MonotoneOn (forceResponse R σ) (Ici 0) ∧
      Tendsto (forceResponse R σ) atTop (𝓝 R)

/-- **Small initial dose.** The excess of the final cumulative force of infection over the
initial one is quadratic, with coefficient `R σ(0) / 2`.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5, item 1
(numbering as in arXiv:2409.17278). -/
theorem_wanted tendsto_finalSize_sub_div_sq {R : ℝ} (hR : 0 < R) {ν : Measure ℝ} {σ : ℝ → ℝ}
    (hσ : IsDistributedResistance ν σ) {z : ℝ → ℝ} (hz : IsFinalSizeCurve R σ z) :
    Tendsto (fun x => (z x - x) / x ^ 2) (nhdsWithin 0 (Ioi 0)) (𝓝 (R * σ 0 / 2))

/-- **The smooth branch.** If the slope of the force response stays below one, the final
cumulative force of infection is determined by the initial one, the curve is twice
continuously differentiable with the stated derivative, its slope is `1` at the origin and
tends to `1` at infinity, and its second derivative at the origin is `R σ(0)`.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5, item 2
(numbering as in arXiv:2409.17278). -/
theorem_wanted exists_unique_smooth_finalSizeCurve {R : ℝ} (hR : 0 < R) {ν : Measure ℝ}
    {σ : ℝ → ℝ} (hσ : IsDistributedResistance ν σ)
    (hslope : ∀ y ∈ Ici (0 : ℝ), forceResponseDeriv R σ y < 1) :
    ∃ z : ℝ → ℝ, IsFinalSizeCurve R σ z ∧
      (∀ z' : ℝ → ℝ, IsFinalSizeCurve R σ z' → ∀ x ∈ Ici (0 : ℝ), z' x = z x) ∧
      (∀ x ∈ Ici (0 : ℝ),
        HasDerivWithinAt z (1 - forceResponseDeriv R σ (z x))⁻¹ (Ici 0) x) ∧
      ContinuousOn (fun x => (1 - forceResponseDeriv R σ (z x))⁻¹) (Ici 0) ∧
      (1 - forceResponseDeriv R σ (z 0))⁻¹ = 1 ∧
      Tendsto (fun x => (1 - forceResponseDeriv R σ (z x))⁻¹) atTop (𝓝 1) ∧
      HasDerivWithinAt (fun x => (1 - forceResponseDeriv R σ (z x))⁻¹) (R * σ 0) (Ici 0) 0

/-- **The jump.** If the slope of the force response exceeds one somewhere, no final-size
curve is continuous: every solution of the relation has a discontinuity on the nonnegative
half-line.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5, item 3
(numbering as in arXiv:2409.17278). -/
theorem_wanted not_continuousOn_finalSizeCurve {R : ℝ} (hR : 0 < R) {ν : Measure ℝ}
    {σ : ℝ → ℝ} (hσ : IsDistributedResistance ν σ) {z₂ : ℝ} (hz₂ : 0 ≤ z₂)
    (hslope : 1 < forceResponseDeriv R σ z₂) {z : ℝ → ℝ} (hz : IsFinalSizeCurve R σ z) :
    ¬ ContinuousOn z (Ici 0)

/-- **The shape.** The final-size curve is convex below an initial dose whose image lies in
a range where the density increases, and concave above an initial dose beyond which the
density vanishes.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5, item 4
(numbering as in arXiv:2409.17278). -/
theorem_wanted convexOn_concaveOn_finalSizeCurve {R : ℝ} (hR : 0 < R) {ν : Measure ℝ}
    {σ : ℝ → ℝ} (hσ : IsDistributedResistance ν σ)
    (hslope : ∀ y ∈ Ici (0 : ℝ), forceResponseDeriv R σ y < 1)
    {z : ℝ → ℝ} (hz : IsFinalSizeCurve R σ z) :
    (∀ m₁ ∈ Ici (0 : ℝ), MonotoneOn σ (Icc 0 (z m₁)) → ConvexOn ℝ (Icc 0 m₁) z) ∧
      ∀ m₂ ∈ Ici (0 : ℝ), (∀ m ∈ Ici m₂, σ m = 0) → ConcaveOn ℝ (Ici m₂) z

end WantedExt.Biology.Epidemiology.FinalSizeDistributedResistanceWanted
