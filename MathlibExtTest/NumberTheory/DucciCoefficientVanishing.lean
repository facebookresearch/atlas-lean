/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DucciCoefficientVanishing

open MathlibExt.NumberTheory.DucciWanted

-- In row 9 at length 6, s = 2 collects j = 1 and 7: 9 + 36 = 45.
example : ((ducciCoeff 6 9 2 : ℤ) : ZMod 3) = 0 := by
  have h : ducciCoeff 6 9 2 = 45 := by
    rw [ducciCoeff_eq_sum]
    decide
  rw [h]
  decide

-- In the same row, s = 4 is allowed and collects j = 3 and 9: 84 + 1 = 85.
example : ((ducciCoeff 6 9 4 : ℤ) : ZMod 3) = 1 := by
  have h : ducciCoeff 6 9 4 = 85 := by
    rw [ducciCoeff_eq_sum]
    decide
  rw [h]
  decide

example : ((ducciCoeff 6 9 2 : ℤ) : ZMod 3) = 0 := by
  refine ducciCoeff_vanish_mod 3 1 2 3 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_
  rintro ⟨b, _, hb⟩
  simp only [pow_one] at hb
  omega
