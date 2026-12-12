/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DoubleAuctionSpread
import Mathlib.Tactic

open MathlibExt.GameTheory.DoubleAuctionSpread

example : surplus (fun j => if j=0 then 8 else 2) (fun j => if j=0 then 3 else 4) 2=3 := by
  norm_num [surplus, Finset.sum_range_succ]
