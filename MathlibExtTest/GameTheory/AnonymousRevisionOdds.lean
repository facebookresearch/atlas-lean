/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AnonymousRevisionOdds
import Mathlib.Tactic

open MathlibExt.GameTheory.AnonymousRevisionOdds

example : Stationary 2 (fun _ => 1 / 2) (fun k => if k=1 then 2 else 1) := by
  constructor
  · norm_num
  · intro k h; have e : k=0 := by omega
    subst k; norm_num
