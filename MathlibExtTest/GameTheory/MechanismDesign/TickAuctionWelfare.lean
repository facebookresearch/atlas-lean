/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TickAuctionWelfare
import Mathlib.Tactic

open MathlibExt.GameTheory.TickAuctionWelfare

example : let w := fun x : Bool → ℕ => decide (x false < x true)
    utility w (fun i => if i then 5 else 1) 2 (fun _ => 1) false = -1 := by norm_num [utility]
