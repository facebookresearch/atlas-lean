/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.BackwardCoordinateBarriers
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open Set MathlibExt.Analysis.ODE

-- Different speeds in the two coordinates, including both endpoints of the interval.
example {a b t : ℝ} (ht : t ∈ Icc a b) : t ≤ b ∧ 2 * t ≤ 2 * b := by
  apply le_endpoint_of_positive_left_derivatives (x := id) (y := fun r => 2 * r)
    continuous_id.continuousOn (continuous_const.mul continuous_id).continuousOn _ t ht
  intro r _ _ _
  exact ⟨1, 2, one_pos, zero_lt_two, (hasDerivAt_id r).hasDerivWithinAt,
    by simpa using ((hasDerivAt_id r).const_mul 2).hasDerivWithinAt (s := Iio r)⟩
