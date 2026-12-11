/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.WeightedBellDefect
public meta import MathlibExt.Complexity.WeightedBellDefect

import Mathlib.Tactic
open BellDefect
#guard defect (· && ·)
#guard !defect (· ^^ ·)
example : loss (fun x y => if x && y then 1/10 else 3/10) (· && ·)
    (fun _ => false) (fun _ => false) = 1/10 := by norm_num [loss,Fintype.sum_bool]
