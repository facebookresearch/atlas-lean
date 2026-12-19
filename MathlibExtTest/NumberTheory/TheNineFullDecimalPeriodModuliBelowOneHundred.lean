/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheNineFullDecimalPeriodModuliBelowOneHundred

open MetaMathlibExt

example : orderOf (10 : ZMod 97) = 96 := by
  apply ((the_nine_full_decimal_period_moduli_below_one_hundred.1 97
    (by decide) (by decide) (by decide)).2).mpr
  decide
