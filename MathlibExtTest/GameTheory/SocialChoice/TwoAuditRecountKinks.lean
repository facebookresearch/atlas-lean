/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.TwoAuditRecountKinks
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoAuditRecountKinks

example : recount ![1, 0, 0] ![0, 0, 1]=2 / 7 := by norm_num [recount]
