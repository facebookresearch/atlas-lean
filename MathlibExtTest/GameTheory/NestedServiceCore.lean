/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NestedServiceCore
import Mathlib.Tactic

open MathlibExt.GameTheory.NestedServiceCore

example : excess (fun i : Bool => if i then 4 else 2) (fun i => if i then -2 else 5)
    {false} = 3 := by norm_num [excess]
