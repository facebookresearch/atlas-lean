/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BalancedMixedImplementation
import Mathlib.Tactic

open MathlibExt.GameTheory.BalancedMixedImplementation

example : mean (fun _ : Bool => 1 / 2) (fun _ : Bool => 1 / 2)
    (fun i j => if i && j then 8 else 0)=2 := by norm_num [mean]
