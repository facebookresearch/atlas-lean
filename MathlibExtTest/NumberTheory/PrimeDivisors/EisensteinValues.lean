/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeDivisors.EisensteinValues

example : (3 : ℤ) ∣ 7 ^ 2 + 7 * 4 + 4 ^ 2 ∧ ¬(9 : ℤ) ∣ 7 ^ 2 + 7 * 4 + 4 ^ 2 := by
  obtain ⟨h₁,h₂⟩ := Int.three_dvd_eisenstein_value (x := 7) (y := 4) ⟨-1, 2, by decide⟩
  exact ⟨h₁.mpr (by decide), h₂⟩
