/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadovanPerrinFundamentalRho

open MetaMathlibExt

-- The last fundamental sequence starts with two zeros and one.
example : padovanPerrinFundamental (1 : ℤ) 1 1 2 3 0 = 0 := by
  rw [padovanPerrinFundamental_last_eq_rho_all 1 1 1 2 (by decide)]
  decide

example : padovanPerrinFundamental (1 : ℤ) 1 1 2 3 2 = 1 := by
  rw [padovanPerrinFundamental_last_eq_rho_all 1 1 1 2 (by decide)]
  decide

-- This is a nonzero tail value from the source table.
example : padovanPerrinFundamental (1 : ℤ) 1 1 2 3 11 = 5 := by
  rw [padovanPerrinFundamental_last_eq_rho 1 1 1 2 (by decide) (by decide) 11 (by decide)]
  decide

-- The general statement includes zero coefficients and arbitrary commutative rings.
example : padovanPerrinFundamental (1 : ℤ) 0 1 2 2 0 = padovanPerrinRho 1 0 1 2 2 := by
  simpa using (kPadovanPerrinFundamental_eq_rho (0 : ℤ) 0).2

#print axioms padovanPerrinFundamental_last_eq_rho
#print axioms padovanPerrinFundamental_eq_rho
#print axioms kPadovanPerrinFundamental_eq_rho
