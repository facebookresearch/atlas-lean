/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.QuorumOpponentWindow
import Mathlib.Tactic

open MathlibExt.GameTheory.QuorumOpponentWindow

example : utility 3 2 1 1 0= -1 := by norm_num [utility]
