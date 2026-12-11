/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeAdicPureCubicUnitCrossesExponentialRadius

open MetaMathlibExt

example {K : Type*} [NormedField K] [NormedAlgebra ℚ_[3] K] [IsUltrametricDist K]
    (hK : Module.finrank ℚ_[3] K = 3) (t : K) (ht : t ^ 3 = 2) :
    ‖(t - 1) ^ 3 - 1‖ ^ 2 < ‖(t - 1) - 1‖ ^ 2 := by
  obtain ⟨_,_,_,_,h,j⟩ := three_adic_pure_cubic_unit_crosses_exponential_radius hK t ht
  exact h.trans j
