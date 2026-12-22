/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ApprovalTieResponse
import Mathlib.Tactic

open MathlibExt.GameTheory.ApprovalTieResponse

example : payoff (fun _ : Unit => 3) (fun _ : Bool => 7) ∅ {true}=5 := by norm_num [payoff]
