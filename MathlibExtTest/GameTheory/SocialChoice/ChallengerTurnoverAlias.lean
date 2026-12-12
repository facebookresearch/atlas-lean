/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ChallengerTurnoverAlias
import Mathlib.Tactic

open MathlibExt.GameTheory.ChallengerTurnoverAlias

example : readings (1 / 4) (3 / 4) (1 / 2) = (1 / 2, 3 / 16) := by norm_num [readings]
