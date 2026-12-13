/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.BeatpathLockSeparation
import Mathlib.Tactic

open MathlibExt.GameTheory.BeatpathLockSeparation

example : victory 2 1=12 ∧ victory 3 0=2 := by decide +kernel
