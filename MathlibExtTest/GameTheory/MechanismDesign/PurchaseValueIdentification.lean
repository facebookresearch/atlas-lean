/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PurchaseValueIdentification
import Mathlib.Tactic

open MathlibExt.GameTheory.PurchaseValueIdentification

example : loss (fun b : Bool => if b then 5 else 2) (fun _ => 1) id 3=3 := by norm_num [loss]
