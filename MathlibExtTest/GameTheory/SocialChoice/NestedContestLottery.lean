/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.NestedContestLottery
import Mathlib.Tactic

open MathlibExt.GameTheory.NestedContestLottery

example : margin (fun i j : Bool => if i=j then 0 else if i then 3 else -3)
    (fun b => if b then 1 else 0) false=3 := by norm_num [margin]
