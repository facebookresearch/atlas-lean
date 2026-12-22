/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.NeutralMedianGradePath
import Mathlib.Tactic

open MathlibExt.GameTheory.NeutralMedianGradePath

example : vote 2 0 + vote 0 2 + vote 4 4=0 := by decide
