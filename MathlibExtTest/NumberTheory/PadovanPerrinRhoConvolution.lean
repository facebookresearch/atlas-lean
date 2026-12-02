/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadovanPerrinRhoConvolution
import Mathlib.Data.ZMod.Basic

open MetaMathlibExt

-- The expansion is valid over a ring with zero divisors, with a nonzero tail value.
example : padovanPerrinFundamental (2 : ZMod 6) 3 1 2 3 6 = 4 := by
  let v := padovanPerrinFundamental (2 : ZMod 6) 3 1 2 3
  have h := padovanPerrin_eq_sum_rho (2 : ZMod 6) 3 1 2 (by decide) (by decide) v
    (padovanPerrinFundamental_isSolution 2 3 1 2 3) 6 (by decide)
  apply h.trans
  decide +kernel

-- No nonzero coefficient assumption is needed.
example (v : ℕ → ℤ) (hv : (padovanPerrinRecurrence 0 0 1 2).IsSolution v) : v 3 = 0 := by
  have h := padovanPerrin_eq_sum_rho (0 : ℤ) 0 1 2 (by decide) (by decide) v hv 3 (by decide)
  simpa using h

#print axioms padovanPerrin_eq_sum_rho
