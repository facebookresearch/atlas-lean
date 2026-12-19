/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicLogarithmRatioForThreeAndFive

open MetaMathlibExt NormedSpace

example : ∃ η : ℤ_[2], exp ((η : ℚ_[2]) * log (5 : ℚ_[2])) = -3 ∧
    PadicInt.toZModPow 14 η = 9891 := by
  obtain ⟨η, h, -, -, h14, -⟩ := dyadic_logarithm_ratio_three_five
  exact ⟨η, (h η).mpr rfl, h14⟩
