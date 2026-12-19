/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.AmendmentLastSlotControl
import Mathlib.Tactic

open MathlibExt.GameTheory.AmendmentLastSlotControl

example : duel 4 3 2 1 3=3 ∧ duel 4 3 2 0 3=0 := by decide
