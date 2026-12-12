/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.QuadraticVoiceRoster
import Mathlib.Tactic

open MathlibExt.GameTheory.QuadraticVoiceRoster

example : expense 2 8 = 22 := by norm_num [expense]
