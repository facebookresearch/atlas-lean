/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.UnreportedLastPairBox
import Mathlib.Tactic

open MathlibExt.GameTheory.UnreportedLastPairBox

example : points (0 : ℕ) 1 id true 0=1 ∧ points (0 : ℕ) 1 id true 1=0 := by decide
