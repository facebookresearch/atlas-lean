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
  arXiv:2409.17278, Section 6 (Lemma 6.1, Theorems 6.2–6.5); the existence and uniqueness of
  the minimal final size are Theorem 5.1. "Item n" below is the page's numbering.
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

The derivative identity is the Leibniz rule for a parametric integral whose variable appears
in both the upper limit and the integrand; it is left wanted here for that reason.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Lemma 6.1 with
(6.1)–(6.6) (numbering as in arXiv:2409.17278). -/
theorem_wanted hasDerivWithinAt_forceResponse {R : ℝ} (hR : 0 < R) {ν : Measure ℝ} {σ : ℝ → ℝ}
    (hσ : IsDistributedResistance ν σ) :
    (∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt (forceResponse R σ) (forceResponseDeriv R σ y)
        (Ici 0) y) ∧
      MonotoneOn (forceResponse R σ) (Ici 0) ∧
      Tendsto (forceResponse R σ) atTop (𝓝 R)

/-- **Small initial dose.** The excess of the final cumulative force of infection over the
initial one is quadratic, with coefficient `R σ(0) / 2`.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Theorem 6.2
(the page's item 1) (numbering as in arXiv:2409.17278). -/
theorem_wanted tendsto_finalSize_sub_div_sq {R : ℝ} (hR : 0 < R) {ν : Measure ℝ} {σ : ℝ → ℝ}
    (hσ : IsDistributedResistance ν σ) {z : ℝ → ℝ} (hz : IsFinalSizeCurve R σ z) :
    Tendsto (fun x => (z x - x) / x ^ 2) (nhdsWithin 0 (Ioi 0)) (𝓝 (R * σ 0 / 2))

/-- **The smooth branch.** If the slope of the force response stays below one, the final
cumulative force of infection is determined by the initial one, the curve is continuously
differentiable with derivative `(1 - F'(z x))⁻¹` continuous on the half-line, its slope is
`1` at the origin and tends to `1` at infinity, and the slope function has derivative `R σ(0)`
at the origin — the source's `z''(0)`.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Theorem 6.4
(the page's item 2) (numbering as in arXiv:2409.17278). -/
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

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Theorem 6.5
(the page's item 3) (numbering as in arXiv:2409.17278). -/
theorem_wanted not_continuousOn_finalSizeCurve {R : ℝ} (hR : 0 < R) {ν : Measure ℝ}
    {σ : ℝ → ℝ} (hσ : IsDistributedResistance ν σ) {z₂ : ℝ} (hz₂ : 0 ≤ z₂)
    (hslope : 1 < forceResponseDeriv R σ z₂) {z : ℝ → ℝ} (hz : IsFinalSizeCurve R σ z) :
    ¬ ContinuousOn z (Ici 0)

/-- **The shape.** The final-size curve is convex below an initial dose whose image lies in
a range where the density increases, and concave above an initial dose beyond which the
density vanishes.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Theorem 6.3
(the page's item 4), which has no slope condition for the minimal curve (numbering as in
arXiv:2409.17278). -/
theorem_wanted convexOn_concaveOn_finalSizeCurve {R : ℝ} (hR : 0 < R) {ν : Measure ℝ}
    {σ : ℝ → ℝ} (hσ : IsDistributedResistance ν σ)
    {z : ℝ → ℝ} (hz : IsFinalSizeCurve R σ z) :
    (∀ m₁ ∈ Ici (0 : ℝ), MonotoneOn σ (Icc 0 (z m₁)) → ConvexOn ℝ (Icc 0 m₁) z) ∧
      ∀ m₂ ∈ Ici (0 : ℝ), (∀ m ∈ Ici m₂, σ m = 0) → ConcaveOn ℝ (Ici m₂) z

end WantedExt.Biology.Epidemiology.FinalSizeDistributedResistanceWanted
