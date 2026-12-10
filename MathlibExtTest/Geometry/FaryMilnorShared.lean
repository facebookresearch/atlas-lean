/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Geometry.FaryMilnorShared

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

-- A constant curve has zero velocity.
example (p : Space) (t : ℝ) : velocity (fun _ => p) t = 0 := by
  simp [velocity]

-- A straight line traversed at constant speed has its direction as velocity.
example (p v : Space) (t : ℝ) : velocity (fun s => p + s • v) t = v := by
  simpa [velocity] using HasDerivAt.deriv (((hasDerivAt_id t).smul_const v).const_add p)
