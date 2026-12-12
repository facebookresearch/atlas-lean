/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RankPrefixEnvelope
import Mathlib.Tactic

open MathlibExt.GameTheory.RankPrefixEnvelope

example : margin 2 (fun j => if j=0 then 1 else if j=1 then -2 else 1)
    (fun j => if j=0 then 1 else 0) = 1 := by norm_num [margin, Finset.sum_range_succ]
