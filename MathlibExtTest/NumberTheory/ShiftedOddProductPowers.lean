/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedOddProductPowers

/-! # A sharp gain of one binary digit for a negative shift -/

open MetaMathlibExt

-- For e=2, A=-2 and B=0 the unpowered difference is 35−3=32.
-- Squaring the two odd products gives 1225−9=1216, divisible by 64 but not by 128.
example : (64 : ℤ) ∣ 1216 ∧ ¬ (128 : ℤ) ∣ 1216 := by
  refine ⟨?_, by decide⟩
  have h := oddSet_product_power_shift_congr (-2) 0 1 2 (by decide)
  convert h using 1 <;> decide +kernel
