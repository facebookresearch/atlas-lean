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
  obtain ⟨_,_,_,_,h,j⟩ := norm_cbrt_two_sub_one_pow_three_sub_one_sq_lt hK t ht
  exact h.trans j
