/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Integrals of affine-plus-reciprocal and quadratic functions -/

public section

open MeasureTheory Set

namespace intervalIntegral

/-- For real constants with `q ≠ 0` and `p + q*x > 0` everywhere between `u` and `v`, the
interval integral of `A + B*x + C/(p+q*x)` is `F(v)-F(u)`, where
`F(x)=A*x + B*x²/2 + (C/q)*log(p+q*x)`. The endpoints may be in either order. -/
theorem integral_affine_reciprocal (A B C p q u v : ℝ) (hq : q ≠ 0)
    (hpos : ∀ x ∈ uIcc u v, 0 < p + q * x) :
    let F := fun x => A * x + B * x ^ 2 / 2 + C / q * Real.log (p + q * x)
    (∫ x in u..v, A + B * x + C / (p + q * x)) = F v - F u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hid := hasDerivAt_id x
    have hd := ((hid.const_mul A).add (((hid.pow 2).const_mul B).div_const 2)).add
      ((((hid.const_mul q).const_add p).log (hpos x hx).ne').const_mul (C / q))
    apply hd.congr_deriv
    dsimp
    field_simp [hq, (hpos x hx).ne']
  · apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun x hx => (hpos x hx).ne'))

/-- For arbitrary real coefficients and endpoints, the oriented interval integral of
`A + B*x + C*x²` from `u` to `v` is `F(v)-F(u)` for `F(x)=A*x+B*x²/2+C*x³/3`. -/
theorem integral_quadratic (A B C u v : ℝ) :
    let F := fun x => A * x + B * x ^ 2 / 2 + C * x ^ 3 / 3
    (∫ x in u..v, A + B * x + C * x ^ 2) = F v - F u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have hid := hasDerivAt_id x
    apply (((hid.const_mul A).add (((hid.pow 2).const_mul B).div_const 2)).add
      (((hid.pow 3).const_mul C).div_const 3)).congr_deriv
    dsimp
    ring
  · exact (by fun_prop : Continuous (fun x : ℝ => A + B * x + C * x ^ 2)).intervalIntegrable _ _

end intervalIntegral
