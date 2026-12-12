/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CreditedRentalBuyout
import Mathlib.Tactic

open MathlibExt.GameTheory.CreditedRentalBuyout

example : cash 3 (1 / 2) (fun j => if j<2 then 0 else 1) 3 = 7 / 2 := by
  norm_num [cash, Finset.sum_range_succ]
