/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WelfareContrastBasis
import Mathlib.Tactic

open MathlibExt.GameTheory.WelfareContrastBasis

example : value (fun i j : Bool => if i=j then 1 else -1) (fun i j => if i && j then 4 else 0)
    (fun _ _ => 0)=4 := by norm_num [value]
