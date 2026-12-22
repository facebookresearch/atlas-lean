/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ApprovalTradeDistance
import Mathlib.Tactic

open MathlibExt.GameTheory.ApprovalTradeDistance

example : shift (fun _ => 3) 0 1 1=4 := by decide
