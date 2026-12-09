/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-! # Rayleigh's inflection-point criterion -/

open Set

namespace WantedExt.Physics

/-- Rayleigh's inflection-point criterion for an ideal parallel shear flow `U(z)eₓ` between
the walls `z = -h` and `z = h`. Let `h > 0`, let the real velocity profile `U` and complex
vertical velocity amplitude `w` be twice continuously differentiable on `[-h, h]`, and let
`k > 0` and `c.im ≠ 0`. If `w` is nonzero somewhere in the channel, vanishes at both walls,
and satisfies `(U - c)(w'' - k²w) - U''w = 0` throughout the channel, then `U''` takes both
strictly positive and strictly negative values in `(-h, h)` and vanishes at an interior point.

All derivatives are taken within the closed channel: `iteratedDerivWithin 2` represents the
second derivative, one-sided at the walls and the ordinary second derivative in the interior.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 5.4,
Eqs. (5.41)–(5.46), and Section 5.4.1, "Rayleigh's Criterion", Eqs. (5.47)–(5.49), pp. 205–209.
https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf -/
public theorem_wanted rayleigh_inflection_point_criterion
    (h : ℝ) (hh : 0 < h) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 2 U (Icc (-h) h))
    (k : ℝ) (hk : 0 < k) (c : ℂ) (hc : c.im ≠ 0)
    (w : ℝ → ℂ) (hw : ContDiffOn ℝ 2 w (Icc (-h) h))
    (hwall_left : w (-h) = 0) (hwall_right : w h = 0)
    (hnontrivial : ∃ z ∈ Icc (-h) h, w z ≠ 0)
    (hRayleigh : ∀ z ∈ Icc (-h) h,
      ((U z : ℂ) - c) *
          (iteratedDerivWithin 2 w (Icc (-h) h) z - (k : ℂ) ^ 2 * w z) -
        ((iteratedDerivWithin 2 U (Icc (-h) h) z : ℝ) : ℂ) * w z = 0) :
    (∃ zpos ∈ Ioo (-h) h, 0 < iteratedDerivWithin 2 U (Icc (-h) h) zpos) ∧
    (∃ zneg ∈ Ioo (-h) h, iteratedDerivWithin 2 U (Icc (-h) h) zneg < 0) ∧
    ∃ z₀ ∈ Ioo (-h) h, iteratedDerivWithin 2 U (Icc (-h) h) z₀ = 0

end WantedExt.Physics
