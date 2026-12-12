/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.AdjointMoment

/-! Test the endpoint order and the inhomogeneous term on `y(t)=t`, `w(t)=1`. -/

@[expose] public section

open MeasureTheory Set

example (a b : ℝ) (hab : a ≤ b) : ∫ _ in a..b, (1 : ℝ) = b - a := by
  have h := ScalarVariation.integral_source_mul_adjoint hab (y := id) (w := fun _ => 1)
    (p := fun _ => 0) (q := fun _ => 1) continuousOn_id continuousOn_const
    (fun t _ => by simpa using hasDerivAt_id t)
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ)) (by simp)
  simp only [id_eq, mul_one] at h
  exact h
