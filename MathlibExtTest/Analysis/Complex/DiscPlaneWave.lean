/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.DiscPlaneWave

/-! Conventions at the disc centre and at the constant spectral parameter. -/

open Complex Complex.UnitDisc

example (z : UnitDisc) : poincareDistance 0 z = 2 * Real.artanh ‖(z : ℂ)‖ := by
  simp [poincareDistance]

example (b : Circle) (z : UnitDisc) : horocyclicWave (I / 2) b z = 1 := by
  simp [horocyclicWave, mul_div_assoc', I_mul_I]
