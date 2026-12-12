/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SeventhPowerFermatUnitSolutionsAllSevenPowers

open MetaMathlibExt PadicInt

example [Fact (Nat.Prime 7)] : ∃ z : ℤ_[7], 1 + 30 ^ 7 = z ^ 7 ∧ toZModPow 2 z = 31 := by
  obtain ⟨_,_,_,_,_,z,_,h,r,_⟩ := seventh_power_fermat_unit_solutions_all_seven_powers
  exact ⟨z,h,r⟩
