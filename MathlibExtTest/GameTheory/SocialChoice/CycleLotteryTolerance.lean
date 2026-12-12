/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CycleLotteryTolerance
import Mathlib.Tactic

open MathlibExt.GameTheory.CycleLotteryTolerance

example : Secure 2 3 1 0 (1 / 2) (1 / 6) (1 / 3) := by norm_num [Secure]
