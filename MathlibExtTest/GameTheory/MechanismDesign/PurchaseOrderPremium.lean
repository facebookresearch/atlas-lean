/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PurchaseOrderPremium
import Mathlib.Tactic

open MathlibExt.GameTheory.PurchaseOrderPremium

example : cost (fun b : Bool => if b then 3 else 1) (fun _ => 1 / 2) 5 [false, true] = 5 / 2 := by
  norm_num [cost]
