/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib
import MathlibExt.Geometry.FaryMilnor

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

-- The theorem applies to any smooth knot of total curvature at most `4π`.
example {r : ℝ → Space} (hr : IsSmoothKnot r) (hK : totalCurvature r ≤ 4 * Real.pi) :
    IsUnknotted r :=
  fary_milnor_total_curvature hr hK

-- The standard circle has velocity `(-sin t, cos t, 0)`.
example (t : ℝ) :
    velocity standardCircle t = WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0] := by
  have hpi : HasDerivAt (fun t : ℝ => ![Real.cos t, Real.sin t, 0])
      ![-Real.sin t, Real.cos t, 0] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos t
    · simpa using Real.hasDerivAt_sin t
    · simpa using hasDerivAt_const t (0 : ℝ)
  have h := (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
  exact h.deriv

-- The standard circle is `2π`-periodic.
example : Function.Periodic standardCircle period := fun t => by
  simp [standardCircle, period, Real.cos_add_two_pi, Real.sin_add_two_pi]
